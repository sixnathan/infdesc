`p ∧ q` ("p and q"): true exactly when both `p` and `q` are true.

Type `∧` as `\and`.

- **To prove** `p ∧ q`: prove both parts, with `constructor` (or `exact ⟨hp, hq⟩`).
- **To use** `h : p ∧ q`: take it apart with `obtain ⟨hp, hq⟩ := h`.

| p | q | p ∧ q |
|---|---|---|
| T | T | T |
| T | F | F |
| F | T | F |
| F | F | F |
