`[Lattice α]`: a partial order in which any two elements have a supremum `a ⊔ b` and an infimum `a ⊓ b`.

## Usage
```
le_sup_left : a ≤ a ⊔ b
le_sup_right : b ≤ a ⊔ b
sup_le : a ≤ c → b ≤ c → a ⊔ b ≤ c
inf_le_left : a ⊓ b ≤ a
inf_le_right : a ⊓ b ≤ b
le_inf : a ≤ b → a ≤ c → a ≤ b ⊓ c
```
Type `\sup` for ⊔ and `\inf` for ⊓.

## Notes
- In `Set α`, `⊔` is `∪` and `⊓` is `∩`. In `ℕ` they are `max` and `min`.
