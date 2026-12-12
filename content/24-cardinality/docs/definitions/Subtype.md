`{x : α // p x}` is the type of elements of `α` that satisfy `p`.

## Usage
```
⟨x, h⟩   -- an element, from x : α and h : p x
ext      -- reduces ⟨x, h⟩ = ⟨y, h'⟩ to x = y
```

## Notes
- A set `s` used as a type, as in `#s`, becomes `{x : α // x ∈ s}`.
