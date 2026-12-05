`monotone_nat_of_le_succ hstep : Monotone s` — a sequence that increases at each step (`hstep : ∀ n, s n ≤ s (n + 1)`) is increasing overall.

`Monotone s` means `∀ a b, a ≤ b → s a ≤ s b`, so `monotone_nat_of_le_succ hstep hmn : s m ≤ s n` for `hmn : m ≤ n`.
