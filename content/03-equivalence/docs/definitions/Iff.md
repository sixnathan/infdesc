`p ↔ q` ("p if and only if q"): `p` and `q` are logically equivalent; it means `(p → q) ∧ (q → p)`.

Type `↔` as `\iff`.

- **To prove** `p ↔ q`: `constructor` gives the goals `p → q` and `q → p`.
- **To use** `h : p ↔ q`:
  - `h.mp : p → q` and `h.mpr : q → p`;
  - `rw [h]` replaces `p` by `q` in the goal (`rw [h] at h2` in a hypothesis);
  - `obtain ⟨hpq, hqp⟩ := h` splits it like an "and".

| p | q | p ↔ q |
|---|---|---|
| T | T | T |
| T | F | F |
| F | T | F |
| F | F | T |
