Replace the goal (or a hypothesis) by a statement that is equal to it by definition.

## Summary

`change e` replaces the goal by `e`, provided Lean can check that `e` and the goal are the same
*by definition* (after unfolding). `change e at h` does the same for hypothesis `h`. It is a way
to say "what this really means is ...", and it makes proofs easier to read.

## Example

    -- ⊢ x ∈ f ⁻¹' (f '' A)
    change f x ∈ f '' A

## Common errors

"type mismatch": the statement you typed is not definitionally equal to the goal. Check for typos,
or use `rw` with a lemma if the two are equal only by a theorem.
