The type `α` is countable: there is an injection `α → ℕ`.

## Usage

```
rw [countable_iff_exists_injective]   -- then give an injection
```

## Notes

- Countable includes finite. A non-empty countable type can be listed: there is a surjection
  `ℕ → α`.
- Lean knows many instances itself: `ℕ`, `ℤ`, `ℚ`, finite types, and products and sums of
  countable types.
