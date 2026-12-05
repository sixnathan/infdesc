`not_le_of_gt : a < b → ¬ b ≤ a`. A strict inequality rules out the reverse non-strict one.

Since `¬ P` is `P → False`, `not_le_of_gt h₁ h₂` proves `False` from `h₁ : a < b` and
`h₂ : b ≤ a`.
