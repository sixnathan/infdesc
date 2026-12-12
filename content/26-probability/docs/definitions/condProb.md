The conditional probability of `A` given `B`.

## Usage
```
condProb A B = prob (A ∩ B) / prob B   -- by definition
unfold condProb
```

## Notes
- If `prob B = 0` it is `0`, because Lean sets `x / 0 = 0`.
