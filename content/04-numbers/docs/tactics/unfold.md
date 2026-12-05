Replaces a defined name by its definition.

## Usage

```
unfold Odd               -- in the goal
unfold Odd at h          -- in hypothesis h
unfold Odd at h ⊢        -- in h and the goal
```

## Example

```
example (n : ℤ) (h : Odd n) : Odd (n + 2) := by
  unfold Odd at h ⊢
  obtain ⟨k, hk⟩ := h
  use k + 1
  rw [hk]
  ring
```

## Notes

Many tactics see through definitions anyway, but unfolding shows you what you are working
with. Type `⊢` as `\|-`.
