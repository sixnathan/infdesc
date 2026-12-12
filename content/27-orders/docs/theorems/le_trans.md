Transitivity: chains two inequalities.

## Usage
```
le_trans : a ≤ b → b ≤ c → a ≤ c
le_trans h1 h2      -- a ≤ c
apply le_trans h1   -- leaves b ≤ c
```
