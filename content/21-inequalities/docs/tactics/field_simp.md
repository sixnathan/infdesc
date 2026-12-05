Clears denominators in a goal (or hypothesis), using facts that they are non-zero.

`field_simp` rewrites a goal like `a / b + c = d / e` to a denominator-free equation such as
`a * e + c * (b * e) = d * b`, when it can show `b ≠ 0` and `e ≠ 0` (from hypotheses like
`hb : b ≠ 0` or `hb : 0 < b` in context, or by simple arguments). It is usually followed by `ring`.

**Example**

    example (x : ℝ) (hx : x ≠ 0) : (x - 1) ^ 2 / x = x - 2 + 1 / x := by
      field_simp
      ring

**Variants:** `field_simp at h` works on hypothesis `h`.

**Common problem:** if a denominator is left over, `field_simp` could not prove it non-zero.
Prove that fact with `have` first.
