Replaces the goal, or a hypothesis, by a statement equal to it by definition.

## Usage
```
change f x ∈ f '' A        -- goal was x ∈ f ⁻¹' (f '' A)
change f x ∈ B at h        -- in hypothesis h
```

## Notes
- It says “what this really means is …”, which makes proofs easier to read.
- "type mismatch": the two aren't equal by definition. If a theorem is needed, use `rw`.
