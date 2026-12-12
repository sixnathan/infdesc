Closes any goal when the hypotheses contain an obvious contradiction.

## Usage
```
contradiction
```
It looks for `hp : p` beside `hnp : ¬p`, a hypothesis `h : False`, or one like `h : a ≠ a`.

## Notes
- It only looks. If reaching `False` takes work, use `exfalso` or `by_contra`.
