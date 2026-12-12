The disjoint union of the types `α` and `β`, with the two kept apart.

## Usage

```
Sum.inl a : α ⊕ β   -- a : α
Sum.inr b : α ⊕ β   -- b : β
Fintype.card (α ⊕ β) = Fintype.card α + Fintype.card β
```

Type `\oplus` for ⊕.

## Notes

- `ℕ ⊕ ℕ` contains two copies of each natural number.
