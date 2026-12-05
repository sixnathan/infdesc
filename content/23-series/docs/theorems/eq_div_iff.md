`eq_div_iff (hc : c ≠ 0) : a = b / c ↔ a * c = b` — clear a non-zero denominator from the right-hand side of an equation.

Example: `rw [eq_div_iff hx']` with `hx' : x - 1 ≠ 0`.
