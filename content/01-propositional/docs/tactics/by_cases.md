Splits the proof into the case where a proposition holds and the case where it does not.

## Usage
```
by_cases h : p    -- one goal with h : p, one with h : ¬p
```

## Notes
- This is the law of excluded middle: every proposition is true or false.
- `p` may be any proposition, even one that appears in no hypothesis.
