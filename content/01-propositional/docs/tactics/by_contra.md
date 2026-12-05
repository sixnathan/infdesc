Proof by contradiction: assumes the negation of the goal and asks you to prove `False`.

## Usage

```
by_contra h
```

If the goal is `p`, this adds `h : ¬p` and changes the goal to `False`.

## Example

```
example (p : Prop) (h : ¬¬p) : p := by
  by_contra hnp
  exact h hnp
```

## Notes

This relies on the law of excluded middle. To prove a goal that is already a negation `¬p`,
`intro hp` is usually more natural than `by_contra`.
