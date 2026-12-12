No element is related to itself.

## Usage
```
IsIrreflexive R := ∀ x, ¬ R x x
```
To prove it, `intro x h` with `h : R x x`, then derive `False`.
