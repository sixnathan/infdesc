Replaces one side of `h : a = b` or `h : p ↔ q` by the other, everywhere in the goal.

## Usage
```
rw [h]          -- a becomes b
rw [← h]        -- b becomes a
rw [h1, h2]     -- one after the other
rw [h] at h2    -- in hypothesis h2
rw [not_or]     -- library lemmas work too
```
Type `\l` for ←.

## Notes
- Afterwards `rw` tries `rfl`, so goals like `q ↔ q` close by themselves.
- “did not find instance of the pattern”: the left side isn't there. Check the direction, or add `at h`.
