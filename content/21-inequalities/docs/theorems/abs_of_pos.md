`abs_of_pos : 0 < a → |a| = a` — a positive number is its own magnitude.

Use it as `rw [abs_of_pos h]` where `h : 0 < a`. With `positivity` you can supply `h` inline when Lean already knows `a`: `rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1))]`.
