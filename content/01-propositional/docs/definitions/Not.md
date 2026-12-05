`¬p` ("not p"): by definition, `p → False`.

Type `¬` as `\not` or `\n`.

- **To prove** `¬p`: assume `p` with `intro hp`, then prove `False`.
- **To use** `hnp : ¬p`: if you also have `hp : p`, then `hnp hp : False`. The tactic
  `contradiction` spots such pairs.

Because `¬p` unfolds to an implication, `show p → False` turns a goal `¬p` into that form.

| p | ¬p |
|---|---|
| T | F |
| F | T |
