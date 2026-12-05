`div_lt_iff₀ (hc : 0 < c) : a / c < b ↔ a < b * c` — multiply out a positive denominator on the left of `<`.

Examples: `rw [div_lt_iff₀ hε] at hN` turns `hN : 1 / ε < N` into `1 < N * ε`; `rw [div_lt_iff₀ (by positivity)]` on a goal `1 / (n + 1) < ε` gives `1 < ε * (n + 1)`.
