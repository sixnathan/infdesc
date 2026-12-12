Turns a congruence into a divisibility statement.

## Usage

```
Int.modEq_iff_dvd : a ≡ b [ZMOD n] ↔ n ∣ b - a
rw [Int.modEq_iff_dvd]        -- in the goal
rw [Int.modEq_iff_dvd] at h   -- in hypothesis h
```
