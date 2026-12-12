`False`: the proposition that is never true. The book writes it ⊥ (contradiction).

## Usage
```
exact hnp hp     -- reach False from hp : p and hnp : ¬p
exfalso          -- change any goal into False
contradiction    -- close any goal when h : False is present
```

## Notes
- There is no direct proof of `False`. You reach it from contradictory hypotheses.
