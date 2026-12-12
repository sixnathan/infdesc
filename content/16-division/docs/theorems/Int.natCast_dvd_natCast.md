Divisibility between natural numbers is the same in ℕ and in ℤ.

## Usage
```
Int.natCast_dvd_natCast : (↑m : ℤ) ∣ ↑n ↔ m ∣ n
Int.natCast_dvd_natCast.mpr h   -- from ℕ to ℤ
Int.natCast_dvd_natCast.mp h    -- from ℤ to ℕ
```
