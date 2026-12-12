`p ∨ q` ("p or q"): true when at least one of `p`, `q` is true (inclusive or).

Type `\or` for ∨.

## Usage
```
left                     -- prove p ∨ q by proving p
right                    -- or by proving q
rcases h with hp | hq    -- use h : p ∨ q: one goal per case
```

| p | q | p ∨ q |
|---|---|---|
| T | T | T |
| T | F | T |
| F | T | T |
| F | F | F |
