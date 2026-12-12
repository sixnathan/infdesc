The forward direction of an equivalence: from `h : p ↔ q`, `h.mp : p → q`.

## Usage
```
theorem Iff.mp (h : p ↔ q) : p → q
```

## Example
```
example (p q : Prop) (h : p ↔ q) (hp : p) : q := h.mp hp
```

## Notes
- `h.mp` is dot notation for `Iff.mp h`. The name comes from *modus ponens*.
