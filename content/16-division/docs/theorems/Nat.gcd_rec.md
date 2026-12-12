One step of the Euclidean algorithm.

## Usage
```
Nat.gcd_rec m n : Nat.gcd m n = Nat.gcd (n % m) m
```

## Example
`Nat.gcd 18 252 = Nat.gcd 0 18 = 18`, since `252 % 18 = 0`.
