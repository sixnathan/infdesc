`IsTransitive R`: `∀ x y z, R x y → R y z → R x z`.

To prove it, `intro x y z hxy hyz`. To use `ht`, write `ht x y z hxy hyz : R x z`.
