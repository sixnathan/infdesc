`[DistribLattice α]`: a lattice in which `⊓` distributes over `⊔`, and then also `⊔` over `⊓`.

## Usage
```
inf_sup_left : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c
inf_sup_right : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c
sup_inf_left : a ⊔ b ⊓ c = (a ⊔ b) ⊓ (a ⊔ c)
```

## Notes
- Sets and linear orders are distributive.
