`[PartialOrder α]` equips `α` with a relation `≤` that is reflexive, antisymmetric and transitive.

## Usage
```
le_rfl : a ≤ a
le_antisymm : a ≤ b → b ≤ a → a = b
le_trans : a ≤ b → b ≤ c → a ≤ c
```

## Notes
- `≤` on `ℕ`, `ℤ` or `ℝ` is total. `⊆` on `Set α` is not: two sets may be incomparable.
- `a < b` means `a ≤ b ∧ ¬ b ≤ a`.
