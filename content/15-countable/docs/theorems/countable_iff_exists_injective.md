`countable_iff_exists_injective α : Countable α ↔ ∃ f : α → ℕ, Function.Injective f`.

The definition of countability: some injection labels the elements of `α` by natural numbers.

## Example

    rw [countable_iff_exists_injective]
    use f        -- your injection α → ℕ
