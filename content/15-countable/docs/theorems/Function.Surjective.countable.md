`Function.Surjective.countable [Countable α] (hf : Function.Surjective f) : Countable β` for `f : α → β`.

The image of a countable type under a surjection is countable.

## Example

    apply Function.Surjective.countable (f := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)

names the surjection and leaves you to prove it is surjective.
