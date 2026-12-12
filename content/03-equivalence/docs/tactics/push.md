`push Not` moves negations inwards through ∧, ∨, →, ∀ and ∃ until they sit next to basic statements.

## Usage
```
push Not          -- on the goal
push Not at h     -- on hypothesis h
```

| before | after |
|---|---|
| `¬¬p` | `p` |
| `¬(p ∧ q)` | `p → ¬q` |
| `¬(p ∨ q)` | `¬p ∧ ¬q` |
| `¬(p → q)` | `p ∧ ¬q` |
| `¬ ∀ x, P x` | `∃ x, ¬ P x` |
| `¬ ∃ x, P x` | `∀ x, ¬ P x` |

## Notes
- With numbers it also turns `¬ a < b` into `b ≤ a` and `¬ a = b` into `a ≠ b`.
- Older code calls it `push_neg`, now deprecated.
