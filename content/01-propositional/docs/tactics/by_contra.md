Proof by contradiction: assumes the negation of the goal and asks you to prove `False`.

## Usage
```
by_contra h    -- goal p becomes False, with h : ¬p
```

## Notes
- It relies on the law of excluded middle.
- For a goal that is already a negation `¬p`, `intro hp` is usually more natural.
