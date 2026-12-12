The reverse direction of an equivalence: from `h : p ↔ q`, `h.mpr : q → p`.

## Usage
```
theorem Iff.mpr (h : p ↔ q) : q → p
```

## Example
```
example (p q : Prop) (h : p ↔ q) (hq : q) : p := h.mpr hq
```
