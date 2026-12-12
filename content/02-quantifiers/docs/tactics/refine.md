Like `exact`, but the term may contain holes `?_`, and each hole becomes a new goal.

## Usage
```
refine ⟨a, ha, ?_⟩    -- on ∃ x, P x ∧ Q x: witness a, first part ha, second part a new goal
refine ⟨?_, ?_⟩       -- like constructor
```

## Notes
- Holes become goals in the order they appear.
