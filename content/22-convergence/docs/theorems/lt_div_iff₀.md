`lt_div_iff₀ (hc : 0 < c) : a < b / c ↔ a * c < b` — multiply out a positive denominator on the right of `<`.

Example: `rw [lt_div_iff₀ hc] at h` turns `h : x < ε / (|c| + 1)` into `x * (|c| + 1) < ε`.
