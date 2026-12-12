Replaces a defined name by its definition.

## Usage
```
unfold Odd               -- in the goal
unfold Odd at h          -- in hypothesis h
unfold Odd at h ⊢        -- in h and the goal
```
Type `\|-` for ⊢.

## Notes
- Many tactics see through definitions anyway. Unfolding shows you what you are working with.
