`not_le : ¬ a ≤ b ↔ b < a` — the negation of `≤` is the reverse `<`.

After `by_contra hlt` on a goal `a ≤ b`, use `not_le.mp hlt : b < a`.
