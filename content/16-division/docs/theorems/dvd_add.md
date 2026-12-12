A common divisor divides the sum.

## Usage
```
dvd_add : a ∣ b → a ∣ c → a ∣ b + c
```

## Example
```
dvd_add (hb.mul_right x) (hc.mul_right y) : a ∣ b * x + c * y
```
