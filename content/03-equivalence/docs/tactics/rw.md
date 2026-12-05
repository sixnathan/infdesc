Rewrites the goal (or a hypothesis) using an equation `a = b` or an equivalence `p ↔ q`.

## Usage

```
rw [h]              -- replace every a by b in the goal (h : a = b), or p by q (h : p ↔ q)
rw [← h]            -- right to left: replace b by a
rw [h1, h2]         -- several rewrites in a row
rw [h] at h2        -- rewrite in hypothesis h2 instead of the goal
rw [not_or] at h    -- library lemmas work too; their variables are filled in automatically
```

Type `←` as `\l`.

## Example

```
example (α : Type) (P : α → Prop) (a b : α) (h : a = b) (ha : P a) : P b := by
  rw [← h]
  exact ha
```

## Notes

- After rewriting, `rw` tries `rfl`, so a goal like `x = x` or `q ↔ q` closes on its own.
- `rw` fails with "did not find instance of the pattern" when the left side does not occur.
  Check the direction, or whether you meant `at h`.
