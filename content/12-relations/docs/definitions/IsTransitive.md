Relations chain: `R x y` and `R y z` give `R x z`.

## Usage
```
IsTransitive R := ∀ x y z, R x y → R y z → R x z
```
To prove it, `intro x y z hxy hyz`. From `ht`, `ht x y z hxy hyz : R x z`.
