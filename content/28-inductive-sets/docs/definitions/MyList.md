The inductive type of lists with entries in `α`: `nil`, or `cons x xs` with `x` in front of `xs`.

```
inductive MyList (α : Type) where
  | nil : MyList α
  | cons : α → MyList α → MyList α
```

## Usage
```
induction xs with
| nil => ...
| cons x xs ih => ...
```

## Notes
- A copy of Lean's `List`, so that no facts about it come for free.
