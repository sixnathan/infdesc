Membership in an intersection is a conjunction.

## Usage
```
Set.mem_inter_iff x A B : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B
```

## Notes
- The sides agree by definition, so `obtain ⟨ha, hb⟩ := h` and `exact ⟨ha, hb⟩` work without rewriting.
