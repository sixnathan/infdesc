The Archimedean property: some natural number exceeds any real number.

## Usage
```
exists_nat_gt x : ∃ N : ℕ, x < N
obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
```
