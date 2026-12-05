`∃ x, P x` ("there exists x such that P x"): at least one `x` satisfies `P x`.

Type `∃` as `\exists` or `\ex`.

- **To prove** `∃ x, P x`: give a witness `a` with `use a`, then prove `P a`.
  Or all at once: `exact ⟨a, ha⟩`.
- **To use** `h : ∃ x, P x`: name the object it provides with `obtain ⟨x, hx⟩ := h`.
  You learn nothing about `x` beyond `hx : P x`.

**Unique existence.** "There is exactly one `x` with `P x`", written `∃! x, P x` in the book,
means `∃ x, P x ∧ ∀ y, P y → y = x`. Prove it with `refine ⟨a, ha, ?_⟩` and then show any `y`
with `P y` equals `a`.
