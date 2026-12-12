Membership in a Cartesian product.

## Usage
```
Set.mem_prod : p ∈ A ×ˢ B ↔ p.1 ∈ A ∧ p.2 ∈ B
```

## Notes
- For an explicit pair, `(a, b) ∈ A ×ˢ B ↔ a ∈ A ∧ b ∈ B`. `simp` knows this.
