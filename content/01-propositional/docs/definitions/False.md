`False`: the proposition that is never true. The book writes it `⊥` (contradiction).

- There is no way to prove `False` directly; you reach it from contradictory hypotheses,
  e.g. `hnp hp` where `hp : p` and `hnp : ¬p`.
- **To use** `h : False`: anything follows. `exfalso` changes the goal to `False`, and
  `contradiction` closes any goal when `h : False` is present.
