Antisymmetry: to prove `a = b`, prove `a ≤ b` and `b ≤ a`.

## Usage
```
LE.le.antisymm : a ≤ b → b ≤ a → a = b
apply LE.le.antisymm   -- two inequalities to prove
h1.antisymm h2         -- dot notation
```

## Notes
- Mathlib also calls it `le_antisymm`.
