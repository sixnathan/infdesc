`a = b`: `a` and `b` are the same object.

- **To prove** `a = b`: `rfl` if both sides are equal by definition or computation; `ring` for
  algebraic identities; `norm_num` for numerical facts; `linarith` or `omega` from hypotheses.
- **To use** `h : a = b`: `rw [h]` replaces `a` by `b` in the goal; `rw [← h]` goes the other
  way; `rw [h] at h2` rewrites a hypothesis.

`a ≠ b` means `¬ (a = b)`.
