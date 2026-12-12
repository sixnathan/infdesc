Whenever `x` is related to `y`, `y` is related to `x`.

## Usage
```
IsSymmetric R := ∀ x y, R x y → R y x
```
To prove it, `intro x y h`. From `hs : IsSymmetric R`, `hs x y hxy : R y x`.
