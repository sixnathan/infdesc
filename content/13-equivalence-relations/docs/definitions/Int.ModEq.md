`a ≡ b [ZMOD n]`: `a` and `b` are congruent modulo `n`, i.e. have the same remainder on division by `n`.

Defined as `a % n = b % n`. Usually it is easier to work with the divisibility form,
`Int.modEq_iff_dvd : a ≡ b [ZMOD n] ↔ n ∣ b - a`. Type `≡` as `\equiv`.
