`push Not` moves negations inwards through ∧, ∨, →, ∀ and ∃ until they sit next to basic statements.

## Usage

```
push Not            -- on the goal
push Not at h       -- on hypothesis h
```

## Rules it applies

| before | after |
|---|---|
| `¬¬p` | `p` |
| `¬(p ∧ q)` | `p → ¬q` |
| `¬(p ∨ q)` | `¬p ∧ ¬q` |
| `¬(p → q)` | `p ∧ ¬q` |
| `¬ ∀ x, P x` | `∃ x, ¬ P x` |
| `¬ ∃ x, P x` | `∀ x, ¬ P x` |

With numbers it also turns `¬ a < b` into `b ≤ a`, `¬ a = b` into `a ≠ b`, and so on.

## Example

```
example (α β : Type) (R : α → β → Prop) (h : ¬ ∀ x, ∃ y, R x y) : ∃ x, ∀ y, ¬ R x y := by
  push Not at h
  exact h
```

## Notes

`push` is a general tactic that pushes an operation through a term; `push Not` is the
instance for negation. Older Lean code calls this `push_neg`, which is now deprecated.
