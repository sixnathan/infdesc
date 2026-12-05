`p ∨ q` ("p or q"): true when at least one of `p`, `q` is true (inclusive or).

Type `∨` as `\or`.

- **To prove** `p ∨ q`: choose a side with `left` or `right`, then prove it.
- **To use** `h : p ∨ q`: split into cases with `rcases h with hp | hq`.

| p | q | p ∨ q |
|---|---|---|
| T | T | T |
| T | F | T |
| F | T | T |
| F | F | F |
