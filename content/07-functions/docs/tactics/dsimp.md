Simplify using only steps that hold by definition: plug arguments into `fun`s, unfold `∘`, and so on.

## Summary

`dsimp` rewrites the goal with definitional simplifications: `(fun x ↦ 2 * x) 5` becomes
`2 * 5`, `(g ∘ f) x` becomes `g (f x)`, `id x` becomes `x`. Use `dsimp at h` for a hypothesis.
`dsimp only [foo]` unfolds the definition `foo` (or uses the `rfl`-lemma `foo`) and nothing else.

## Example

    -- ⊢ ((fun x ↦ 2 * x) ∘ fun x ↦ x + 3) x = 2 * x + 6
    dsimp
    -- ⊢ 2 * (x + 3) = 2 * x + 6

## Common errors

"dsimp made no progress": there was nothing to unfold. Because `dsimp` only makes definitional
changes, it can't use lemmas like `x + 0 = x` that need a proof (use `simp` or `ring` for those).
