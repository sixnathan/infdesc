The forward direction of an equivalence: if `h : p ↔ q` then `h.mp : p → q`.

## Statement

```
theorem Iff.mp (h : p ↔ q) : p → q
```

## Example

```
example (p q : Prop) (h : p ↔ q) (hp : p) : q := h.mp hp
```

Written with dot notation, `h.mp`, as you would write `Iff.mp h`.
