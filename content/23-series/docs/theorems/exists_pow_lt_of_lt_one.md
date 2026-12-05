`exists_pow_lt_of_lt_one (ha : 0 < a) (hb : b < 1) : ∃ n : ℕ, b ^ n < a` — powers of a number below `1` eventually drop below any positive bound.

When the hypotheses are proved inline, give their types so Lean knows which numbers you mean: `exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)`.
