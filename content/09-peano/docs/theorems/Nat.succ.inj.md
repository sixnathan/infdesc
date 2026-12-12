Peano's axiom that the successor function is injective.

## Usage
```
Nat.succ.inj : m + 1 = n + 1 → m = n
Nat.succ.inj h    -- h : m + 1 = n + 1; gives m = n
```

## Notes
- Numerals count as successors: on `h : 3 = 5` it gives `2 = 4`.
