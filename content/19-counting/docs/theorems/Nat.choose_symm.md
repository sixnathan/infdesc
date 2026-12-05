Symmetry of binomial coefficients: if `h : k ≤ n` then `n.choose (n - k) = n.choose k`.

Choosing the `k` elements you take is the same as choosing the `n - k` you leave.

Example: `have h := Nat.choose_symm (show 2 ≤ 7 by norm_num)` gives
`h : Nat.choose 7 (7 - 2) = Nat.choose 7 2`.
