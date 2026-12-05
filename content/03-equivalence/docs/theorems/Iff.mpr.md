The reverse direction of an equivalence: if `h : p ↔ q` then `h.mpr : q → p`.

## Statement

```
theorem Iff.mpr (h : p ↔ q) : q → p
```

## Example

```
example (p q : Prop) (h : p ↔ q) (hq : q) : p := h.mpr hq
```
