Simplify the goal (or a hypothesis) by rewriting repeatedly with simplification lemmas.

## Summary

- `simp only [h₁, h₂]` rewrites with exactly the listed lemmas (and hypotheses), as often as
  possible, everywhere in the goal, including under `∀`, `∃` and `fun`.
- `simp` rewrites with every lemma Mathlib has tagged `@[simp]` (thousands of them), such as
  `Set.mem_ofPred_eq`, `Set.mem_inter_iff` or `and_true`, and closes the goal if it becomes `True`.
- `simp [h₁, h₂]` uses the simp set plus the listed lemmas.
- `at h` simplifies hypothesis `h` instead; `at h ⊢` does both; `at *` does everything.

## Example

    -- hx : x ∈ {y | P y ∧ Q y}
    simp only [Set.mem_ofPred_eq] at hx
    -- hx : P x ∧ Q x

## Advice

`simp only` is predictable: you know exactly which steps happen. Plain `simp` is powerful but its
result can be hard to predict and may change as Mathlib evolves, so many people use it only to
*finish* goals, or use `simp?` to find out which lemmas it used.

## Common errors

- "simp made no progress": none of the lemmas applied.
- `simp` can leave the goal in a different (but equivalent) form than you expected; look at the
  goal after each `simp`.
- Some levels disable `simp` because it would do all the work.
