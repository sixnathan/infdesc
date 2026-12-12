`p ∧ q` ("p and q"): true exactly when both `p` and `q` are true.

Type `\and` for ∧.

## Usage
```
constructor             -- prove p ∧ q: one goal for p, one for q
exact ⟨hp, hq⟩          -- or build it from both parts
obtain ⟨hp, hq⟩ := h    -- use h : p ∧ q
```

| p | q | p ∧ q |
|---|---|---|
| T | T | T |
| T | F | F |
| F | T | F |
| F | F | F |
