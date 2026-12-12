A set is empty when nothing belongs to it.

## Usage
```
Set.eq_empty_iff_forall_notMem : A = ∅ ↔ ∀ x, x ∉ A
```

## Notes
- To prove `A = ∅`: rewrite, then `intro x hx` and derive `False`.
- To use `h : A = ∅`: rewrite `at h`, then `h x : x ∉ A`.
