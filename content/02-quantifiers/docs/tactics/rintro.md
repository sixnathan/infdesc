Introduces hypotheses and takes them apart with patterns, in one step.

## Usage
```
rintro h ⟨x, hx⟩    -- intro h, then intro and split an ∃ (or ∧)
rintro (hp | hq)    -- intro an ∨, one goal per case
rintro x ⟨hp, hq⟩   -- a variable, then split an ∧
```

## Notes
- `rintro pat` is `intro h` followed by `obtain pat := h`.
- The patterns are those of `obtain`. Put an `|` pattern in parentheses.
