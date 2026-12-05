The involution principle. To show `∑ x ∈ s, f x = 0`, give a map `g` (taking `x` and a proof of
`x ∈ s`) and prove:

1. `f x + f (g x) = 0` (paired terms cancel);
2. `f x ≠ 0 → g x ≠ x` (nonzero terms are not fixed);
3. `g x ∈ s`;
4. `g (g x) = x`.

Usage: `apply Finset.sum_involution (fun x _ => ...)` leaves these four goals in this order. Each
starts with `∀ x (hx : x ∈ s)`, so begin with `intro x hx`.
