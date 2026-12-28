import Lean
import PastaLean
import PastaLean.Server
open Lean PastaLean PastaLean.Server

def backendModules : Array Import := #[
  { module := `PastaLean },
  { module := `Mathlib },
  -- `Libraries` is imported so the `proveFile` pass can elaborate generated programs that
  -- `open Libraries` (numpy/scipy shims) without a second cold import of Mathlib.
  { module := `Libraries }
]

unsafe def initBackend : IO (Core.Context × Environment) := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (loadExts := true) backendModules {}
  let ctx : Core.Context := {
    fileName := "<py2lean>"
    fileMap := default
  }
  pure (ctx, env)

unsafe def main(args : List String) : IO UInt32 := do
  let (ctx, env) ← initBackend
  match args with
  | "--server" :: _ =>
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      runServerLoop stdin stdout ctx env
  | jsStr :: rest =>
      runSingleTask jsStr (rest.headD "term") ctx env
  | [] =>
      IO.eprintln "No JSON input provided"
      return 1
