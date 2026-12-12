Rewrites the goal with simplification lemmas, as often as it can.

## Usage
```
simp only [h₁, h₂]   -- exactly these lemmas, also under ∀, ∃ and fun
simp                 -- every lemma Mathlib tags @[simp]
simp [h₁]            -- the simp set plus h₁
simp at h            -- in h; at h ⊢ for both, at * for all
```

## Notes
- `simp only` is predictable. Plain `simp` is powerful but its result is hard to foresee.
- "simp made no progress": no lemma applied.
- `simp` closes a goal that becomes `True`.
