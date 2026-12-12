Proves an intermediate fact and adds it as a new hypothesis.

## Usage
```
have hq : q := hpq hp    -- proved by a term
have hq : q              -- proved next, as a new goal
```

## Notes
- It is the Lean form of "first, q holds".
- It helps when a fact is needed more than once, and makes long proofs readable.
