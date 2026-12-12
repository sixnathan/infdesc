Membership in an indexed union.

## Usage
```
Set.mem_iUnion : x ∈ ⋃ i, A i ↔ ∃ i, x ∈ A i
```

## Notes
- To prove membership: rewrite, then `use i`.
- To use `h`: rewrite `at h`, then `obtain ⟨i, hi⟩ := h`.
