A coprime factor can be cancelled from a divisibility.

## Usage
```
Nat.Coprime.dvd_of_dvd_mul_left : Nat.Coprime k m → k ∣ m * n → k ∣ n
```

## Example
Since `Nat.Coprime 4 9`, from `4 ∣ 9 * n` you get `4 ∣ n`.
