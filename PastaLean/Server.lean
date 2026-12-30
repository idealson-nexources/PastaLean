import Lean
import PastaLean
import PastaLean.PyGens.Cyclic
import PastaLean.PyAPI.Heap.Cyclic
import PastaLean.PyVerify.Strict.Task
import PastaLean.PyVerify.Strict.SplitTask
import PastaLean.PyVerify.Strict.CallsTask
import PastaLean.PyVerify.Strict.BlocksTask
import TypeInfer

/-!
# The backend's tasks and its server loop

One JSON task per line in, one JSON response per line out. Two programs run this same code: the native
executable (`py2lean.lean`), which imports the environment by itself, and `py2lean_light.lean`, which
`lean` interprets and whose own imports are the environment.
-/
open Lean Meta Elab Term Qq Std
namespace PastaLean.Server

def errorResponse (message : String) : Json :=
  Json.mkObj [("result", Json.bool false), ("error", Json.str message)]

def sanitizeLeanOutput (code : String) : String :=
  code.replace "✝" ""

def successResponse (target : String) (code : Format) : Json :=
  Json.mkObj [("result", Json.bool true), ("lean_" ++ target, Json.str <| sanitizeLeanOutput code.pretty)]

def ensureTarget (jsonTask : Json) (target : String) : Json :=
  match jsonTask.getObjVal? "target" with
  | .ok _ => jsonTask
  | .error _ => (Json.mkObj [("target", Json.str target)]).mergeObj jsonTask

/-- The syntax tree without the marks `_seq: "array"` of the type inference. -/
partial def withoutArrays : Json → Json
  | .arr xs => .arr (xs.map withoutArrays)
  | .obj fields => .mkObj ((fields.toList.filter (·.1 != "_seq")).map fun (k, v) => (k, withoutArrays v))
  | j => j

def runTranslateTask (jsonTask : Json) (ctx : Core.Context) (env : Environment) : IO Json := do
  let target := jsonTask.getObjValAs? String "target" |>.toOption.getD "term"
  let checkCode := jsonTask.getObjValAs? Bool "check" |>.toOption.getD true
  -- Per-request numeric mode (default exact = ℚ). Set before codegen so the literal/annotation
  -- sites lower `float` to `ℚ` or `Float` accordingly.
  let mode := jsonTask.getObjValAs? String "numericMode" |>.toOption.getD "exact"
  PastaLean.numericModeRef.set (if mode == "approx" then .approx else .exact)
  -- Run-twin suffixing (`--mode both`): when emitting the runnable twin, `runSuffix` is `'rn` and
  -- `userNames` lists the user's functions/classes whose references should also be suffixed.
  PastaLean.runSuffixRef.set (jsonTask.getObjValAs? String "runSuffix" |>.toOption.getD "")
  PastaLean.userNamesRef.set ((jsonTask.getObjValAs? (Array String) "userNames" |>.toOption.getD #[]).toList)
  -- Best-effort: degrade a single failing statement to `pyUnsupported` (keep the rest of the function).
  PastaLean.bestEffortRef.set (jsonTask.getObjValAs? Bool "best_effort" |>.toOption.getD false)
  -- `getObjVal?`, not `getObjValAs? Json`: the latter reads a missing key as `null` and defers the
  -- failure to codegen, which then reports a confusing "no 'node_type' field" instead.
  let .ok json := jsonTask.getObjVal? "ast"
    | return errorResponse "Invalid JSON: missing 'ast' field"
  -- Reference semantics (`--heap`): opt-in via the task flag only. Off keeps the value-semantics path.
  PastaLean.heapModeRef.set (jsonTask.getObjValAs? Bool "heap" |>.toOption.getD false)
  -- `Array` backing is for lists that are values; under `--heap` a list is a reference.
  let json := if ← PastaLean.heapModeRef.get then withoutArrays json else json
  -- Generic-element library conversion (`--generic-element α`): `PyAny` positions become `α`.
  PastaLean.genericElemRef.set (jsonTask.getObjValAs? String "genericElement" |>.toOption)
  -- The whole-module `inferTypes` pass (run by the driver) marks each statement `_inferred`; only fall
  -- back to the context-free per-statement stamp when it did not run (a bare term, or on failure).
  let alreadyInferred := (json.getObjVal? "_inferred").toOption.isSome
  -- Generators (`yield`) materialise to a list-building function before anything else, so the
  -- synthesised `append`/`extend`/`return` flow through desugaring and codegen; see
  -- `PyGens/Transform/GeneratorLower.lean`.
  -- When the driver pre-ran the `inferTypes` task, generators + desugaring already happened there
  -- (before inference), so re-running them here would double-desugar; skip straight to codegen.
  let json ← if alreadyInferred then pure json else match PastaLean.lowerGenerators json with
    | .ok lowered => pure lowered
    | .error message => return errorResponse s!"Error generating code: {message}"
  -- Syntactic desugaring (nested `for` targets, walrus, chained assign) runs before codegen; see
  -- `PyGens/Transform/Desugar.lean`.
  let json ← if alreadyInferred then pure json else match PastaLean.desugarAst json (← PastaLean.heapModeRef.get) with
    | .ok desugared => pure desugared
    | .error message => return errorResponse s!"Error generating code: {message}"
  -- Type inference stamps `_ty` on binders whose Lean type the code generator would otherwise
  -- leave for Lean to guess (and get stuck on). See `TypeInfer/`.
  let json := if alreadyInferred then json else TypeInfer.stampNode (TypeInfer.ssaModule json)
  -- Here too: the calls that write in the heap are marked after inference.
  if let .error message := PastaLean.refuseRepeatedMiddle json (← PastaLean.heapModeRef.get) then return errorResponse s!"Error generating code: {message}"
  let code? ← getCodeIO json target.toName ctx env checkCode
  pure <| match code? with
    | .ok code => successResponse target code
    | .error err => errorResponse err

/-- Drop `import …` lines from generated Lean text. The backend has already imported everything at
boot, so the `proveFile` pass elaborates only the *commands* (opens, set_options, defs, theorems). -/
def stripImports (code : String) : String :=
  String.intercalate "\n" <|
    (code.splitOn "\n").filter (fun l => ¬ l.trimAscii.startsWith "import ")

/-- Elaborate an already-generated program (with `:= by taste?` proof obligations) into the warm
boot `env`, letting the `taste?` tactic search each assert and record its winning tactic string into
`PastaLean.tasteWinnersRef`. Returns the winners in elaboration order (one per `taste?`), so the
Python driver can splice each back over the matching `taste?` token. No Mathlib re-import. -/
def runProveFileTask (jsonTask : Json) (env : Environment) : IO Json := do
  let .ok code := jsonTask.getObjValAs? String "code"
    | return errorResponse "proveFile: missing 'code' field or it is not a string"
  PastaLean.tasteWinnersRef.set #[]
  PastaLean.Refute.tasteCounterexamplesRef.set #[]
  let src := stripImports code
  -- `stripImports` drops the leading `import …` lines, so byte offsets recorded against `src` are
  -- shifted left by exactly those removed prefix bytes. Add them back so each winner's `pos` is an
  -- offset into the *original* `code` the Python splicer walks.
  let shift := code.toUTF8.size - src.toUTF8.size
  let inputCtx := Parser.mkInputContext src "<proveFile>"
  let cmdState := Command.mkState env {} {}
  let frontendState ← Lean.Elab.IO.processCommands inputCtx {} cmdState
  let winners ← PastaLean.tasteWinnersRef.get
  let counterexamples ← PastaLean.Refute.tasteCounterexamplesRef.get
  let hasErrors := frontendState.commandState.messages.hasErrors
  pure <| Json.mkObj [
    ("result", Json.bool true),
    ("winners", Json.arr (winners.map (fun (off, p) =>
      Json.mkObj [("pos", toJson (off + shift)), ("proof", Json.str p)]))),
    -- Goals `taste?` refuted (kernel-checked) instead of proving; each carries its `refute_at` line.
    ("counterexamples", Json.arr (counterexamples.map (fun (off, j) =>
      j.mergeObj (Json.mkObj [("pos", toJson (off + shift))])))),
    ("hasErrors", Json.bool hasErrors)
  ]

/-- Search for and cross-check counterexamples (see `PastaLean/PyVerify/Refute/Task.lean`). The program is
elaborated with `taste?` switched off — it is being run, not proved — and every target is then judged in
both worlds against the resulting environment. -/
def runRefuteTask (jsonTask : Json) (env : Environment) : IO Json := do
  let .ok code := jsonTask.getObjValAs? String "code"
    | return errorResponse "refute: missing 'code' field or it is not a string"
  let src := "set_option pastalean.taste.skip true\nset_option pastalean.taste.refute false\n" ++ stripImports code
  let inputCtx := Parser.mkInputContext src "<refute>"
  let cmdState := Command.mkState env {} {}
  let frontendState ← Lean.Elab.IO.processCommands inputCtx {} cmdState
  let env' := frontendState.commandState.env
  let hasErrors := frontendState.commandState.messages.hasErrors
  let mut errors : Array String := #[]
  for m in frontendState.commandState.messages.toList do
    if m.severity == .error && errors.size < 5 then errors := errors.push (← m.toString)
  let coreCtx : Core.Context := { fileName := "<refute>", fileMap := default, maxHeartbeats := 0 }
  -- Generators for user classes among the inputs, elaborated into the environment before searching.
  let targets := ((jsonTask.getObjValAs? (Array Json) "targets").toOption.getD #[]).map PastaLean.Refute.Target.ofJson
  let mut instanceErrors : Array String := #[]
  let cmds ← try
      let (cs, _) ← ((PastaLean.Refute.structInstanceCommands targets).run' {}).toIO coreCtx { env := env' }
      pure cs
    catch e => do instanceErrors := instanceErrors.push s!"generating instances: {e}"; pure #[]
  let env' ← if cmds.isEmpty then pure env' else do
    let inputCtx := Parser.mkInputContext ("namespace PastaLean.User.Root\n" ++ "\n\n".intercalate cmds.toList ++ "\nend PastaLean.User.Root\n") "<refute-instances>"
    let st ← Lean.Elab.IO.processCommands inputCtx {} (Command.mkState env' {} {})
    for m in st.commandState.messages.toList do
      if m.severity == .error then instanceErrors := instanceErrors.push (← m.toString)
    pure st.commandState.env
  try
    let (j, _) ← (((PastaLean.Refute.runRefuteTargets jsonTask).run' {} {}).run' {}).toIO coreCtx { env := env' }
    pure (j.mergeObj (Json.mkObj [("hasErrors", Json.bool hasErrors), ("errors", toJson errors),
      ("generatedInstances", toJson cmds), ("instanceErrors", toJson instanceErrors)]))
  catch e => pure (errorResponse s!"refute: {e}")

/-- Checks a certificate of the strict fragment against the IR and the emitted program (`Strict/Task.lean`). -/
def runCertifyTask (jsonTask : Json) (env : Environment) : IO Json := do
  let .ok code := jsonTask.getObjValAs? String "code"
    | return errorResponse "certify: missing 'code' field or it is not a string"
  let check := if PastaLean.Strict.Splits.asks jsonTask then PastaLean.Strict.Splits.certify
    else if PastaLean.Strict.Calls.asks jsonTask then PastaLean.Strict.Calls.certify
      else if PastaLean.Strict.Blocks.asks jsonTask then PastaLean.Strict.Blocks.certify else PastaLean.Strict.certify
  check jsonTask code fun code => do
    let st ← Lean.Elab.IO.processCommands (Parser.mkInputContext (stripImports code) "<certify>") {}
      (Command.mkState env {} {})
    for m in st.commandState.messages.toList do
      if m.severity == .error then return (st.commandState.env, some (← m.toString))
    return (st.commandState.env, none)

/-- Whole-module type inference: stamp `_ty` on binders using interprocedural (return-type) flow,
so a later per-statement `translate` sees types a single statement couldn't reveal. Returns the
stamped AST for the driver to send back one node at a time. -/
def runInferTypesTask (jsonTask : Json) : IO Json := do
  -- The driver sends this once per file, before any `translate`, so it is the file boundary.
  PastaLean.resetCodegenRegistries
  let .ok ast := jsonTask.getObjVal? "ast"
    | return errorResponse "inferTypes: missing 'ast' field"
  -- Materialise generators (`yield`) to list-builders AND run syntactic desugaring (chained assign,
  -- walrus, nested for-targets) BEFORE inferring — otherwise inference sees the un-split
  -- `a = b = expr` (a multi-`targets` node it can't learn per-target from) and later desugaring
  -- strips the stamps it would have produced. Codegen skips both passes when `_inferred` is set.
  match PastaLean.lowerGenerators ast with
  | .error message => pure <| errorResponse message
  | .ok ast =>
    match PastaLean.desugarAst ast (jsonTask.getObjValAs? Bool "heap" |>.toOption.getD false) with
    | .error message => pure <| errorResponse message
    | .ok ast => pure <| Json.mkObj [("result", Json.bool true), ("ast", TypeInfer.inferModule (TypeInfer.ssaModule ast))]

def handleTaskJson (jsonTask : Json) (ctx : Core.Context) (env : Environment) : IO Json := do
  let .ok task := jsonTask.getObjValAs? String "task"
    | return errorResponse "Invalid JSON: missing 'task' field or it is not a string"
  match task with
  | "translate" => runTranslateTask jsonTask ctx env
  | "cyclicProgram" =>
    match jsonTask.getObjVal? "ast" >>= CyclicGen.generate with
    | .ok code => pure <| Json.mkObj [("result", .bool true), ("lean_command", .str code)]
    | .error msg => pure <| errorResponse msg
  | "inferTypes" => runInferTypesTask jsonTask
  | "proveFile" => runProveFileTask jsonTask env
  | "refute" => runRefuteTask jsonTask env
  | "certify" => runCertifyTask jsonTask env
  -- Library facts the Python driver needs but that must not be duplicated there.
  | "libraryInfo" =>
      pure <| Json.mkObj [
        ("result", Json.bool true),
        ("ioEffectfulLibraries", Json.arr (Libraries.ioEffectfulLibraries.toArray.map Json.str)),
        ("raisingLibraryMembers", Json.arr (Libraries.raisingLibraryMembers.toArray.map Json.str)),
        ("builtinMutatorNames", Json.arr (Libraries.builtinMutatorNames.toArray.map Json.str)),
        ("libraryMutatorMembers", Json.arr (Libraries.libraryMutatorMembers.toArray.map Json.str)),
        ("libraryMembers", Json.mkObj (Libraries.libraryMembers.map fun (lib, members) =>
          (lib, Json.arr (members.toArray.map Json.str)))),
        ("classLibraries", Json.mkObj (Libraries.classLibraries.map fun lib =>
          (lib, Json.str ((Libraries.classLibraryDecls? lib).getD ""))))]
  | _ => pure <| errorResponse s!"Unknown task: {task}"

def handleTaskString (payload : String) (ctx : Core.Context) (env : Environment) : IO Json := do
  match Json.parse payload with
  | .ok jsonTask => handleTaskJson jsonTask ctx env
  | .error err => pure <| errorResponse s!"Error parsing JSON: {err}"

partial def runServerLoop (stdin stdout : IO.FS.Stream) (ctx : Core.Context) (env : Environment) : IO UInt32 := do
  -- `getLine` keeps the trailing newline, so only end-of-stream yields `""`. A hand-rolled
  -- byte-at-a-time reader that strips the newline cannot tell a blank line from EOF, and would
  -- shut the server down on one.
  let rawLine ← stdin.getLine
  if rawLine.isEmpty then
    return 0
  let line := rawLine.trimAscii.toString
  if line.isEmpty then
    runServerLoop stdin stdout ctx env
  else
    let response ← handleTaskString line ctx env
    stdout.putStr <| Lean.Json.compress response ++ "\n"
    stdout.flush
    runServerLoop stdin stdout ctx env

def runSingleTask (payload : String) (defaultTarget : String) (ctx : Core.Context)
    (env : Environment) : IO UInt32 := do
  let stdout ← IO.getStdout
  match Json.parse payload with
  | .ok jsonTask =>
      let response ← handleTaskJson (ensureTarget jsonTask defaultTarget) ctx env
      stdout.putStr <| Lean.Json.compress response ++ "\n"
      stdout.flush
      return 0
  | .error err =>
      IO.eprintln s!"Error parsing JSON: {err}"
      return 1

/-- `#pastalean_serve`: answer the tasks that come on the standard input, in the environment of this file.
The modules are then imported once. (`lean --run py2lean.lean` imports them for itself and a second time
for the tasks: the second copy cannot be mapped at the same addresses and is held in memory.)
While a command runs, Lean gives it an empty input and keeps its output for a message, in its own thread. Another thread
has the streams of the process. (Opened by their names, `/dev/stdout` must be opened to append, not to empty a file that
is there, and macOS refuses that for a pipe.) -/
elab "#pastalean_serve" : command => do
  let ctx : Core.Context := { fileName := "<py2lean>", fileMap := default }
  let env ← getEnv
  let served ← IO.asTask (prio := .dedicated) do runServerLoop (← IO.getStdin) (← IO.getStdout) ctx env
  let code ← IO.ofExcept served.get
  if code != 0 then throwError "the server ended with status {code}"

end PastaLean.Server
