# Où en est la traduction, et ce qui reste

État au 1er janvier 2027, à la mise en veille de ce chantier. *Prouvé* : un théorème. *Testé* : des appels comparés à CPython 3.12. *Supposé* : demandé à qui appelle.

## Livré

- **Règle `blocks`** : `return` dans une boucle, `range` avec départ et pas, `enumerate`, `while` dont la fin est prouvée, `list[bool]`. Un théorème à chaque traduction.
- **Ce que le certificat annonce** (`docs/strict-rules.md`) : `proved.premises`, chaque prémisse, prouvée ou non ; `proved.hypotheses`, pour `calls` et `blocks`, à part : preuve, cohérence, modèle,
  fidélité. `FlagsApart` et `Apart` sont prouvées à chaque traduction. Quand une boucle parcourt une liste qui peut changer, `table_good` et `inner_arguments` ne disent rien de la fonction :
  `hypotheses.plain` est faux et `theorems` est vide.
- **Traduction ordinaire** : cinq familles de programmes lus de travers sont refusées (`tests/test_one_name.py`). `(a > b) - (a < b)`, le produit de deux booléens et `f'{b}'` sont justes.

## Supposé, et dit dans chaque résultat

- Une même liste vide n'est pas donnée sous deux sortes, elle-même ou comme élément. **Python continue, Lean peut lever `TypeError`.**
- Chaque argument a son type et chaque liste est là. Qu'un appel de Python donne un tel tas n'est pas prouvé.
- Qui appelle a assez de place dans la pile : CPython lève sinon `RecursionError`, et Lean rend un résultat.

## Faux, et pas encore refusé (traduction ordinaire seulement ; les cas sont dans `TODO.md`)

- Un booléen parmi des nombres, montré (`max(0, n > 1)`, une liste mêlée, `-> int` qui rend un booléen) : `1` au lieu de `True`. Un nombre donné à un `bool` annoté : `True` au lieu de `1`.
- Un itérateur lu deux fois, les vues d'un dict, un changement dans l'instruction même de l'usage ; avec le tas, un itérateur sur une liste qui change ensuite.
- `fs[0](0)` quand la lambda a une valeur par défaut, et un attribut lu sur la classe : Lean montre `<function>`.

## Pas fait

- La récursion dans les règles strictes : refusée, il manque une borne sur la profondeur.
- `list[bool]` : en faire une dans la fonction ou la rendre, `remove`, `enumerate`, sa longueur dans un `while`.
- O2 (un vérificateur en Lean du texte réuni), C2 (d'autres types) et C10 ne sont pas commencés.
