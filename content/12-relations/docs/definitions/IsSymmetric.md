`IsSymmetric R`: `∀ x y, R x y → R y x`.

To prove it, `intro x y h`. To use `hs : IsSymmetric R`, write `hs x y hxy : R y x`.
