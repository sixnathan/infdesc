Prove two sets (or other extensional objects) are equal by comparing their elements.

## Summary

If the goal is `A = B` for sets `A B : Set α`, then `ext x` introduces a fresh `x : α` and changes
the goal to `x ∈ A ↔ x ∈ B`. This is the axiom of extensionality: sets with the same elements are
equal.

## Example

    -- ⊢ A ∩ B = B ∩ A
    ext x
    -- ⊢ x ∈ A ∩ B ↔ x ∈ B ∩ A

## Variants

- `ext` without a name lets Lean choose a name (often inaccessible, shown with a `✝`); naming it is
  better.
- `ext ⟨a, b⟩` destructures the element, useful for sets of pairs `Set (α × β)`.
- `ext` also proves equality of functions (pointwise) and of many other structures.

## Common errors

`ext` fails when the goal is not an equality of a type Lean knows an extensionality lemma for.
