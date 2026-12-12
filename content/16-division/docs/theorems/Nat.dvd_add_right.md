Once `k` divides `m`, it divides `m + n` exactly when it divides `n`.

## Usage
```
Nat.dvd_add_right (h : k ∣ m) : k ∣ m + n ↔ k ∣ n
```

## Example
```
(Nat.dvd_add_right h).mp h'   -- h' : k ∣ m + n gives k ∣ n
```
