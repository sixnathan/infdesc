Different elements are never related both ways.

## Usage
```
IsAntisymmetric R := ∀ x y, R x y → R y x → x = y
```
To prove it, `intro x y hxy hyx`, then show `x = y`.
