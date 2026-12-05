`Countable α` says that the type `α` is countable: there is an injection `α → ℕ`.

Countable includes finite. A non-empty countable type can be listed as `a₀, a₁, a₂, …` (with
possible repeats), i.e. there is a surjection `ℕ → α`.

Lean knows many instances automatically: `ℕ`, `ℤ`, `ℚ`, products and sums of countable types,
finite types. To prove it by hand, `rw [countable_iff_exists_injective]` and give an injection.
