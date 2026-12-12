Two natural numbers that divide each other are equal.

## Usage
```
dvd_antisymm : a ∣ b → b ∣ a → a = b
apply dvd_antisymm   -- two divisibility goals
```

## Notes
- The standard tool for gcd identities.
- Not on ℤ, where `a ∣ b` and `b ∣ a` only give `a = ±b`.
