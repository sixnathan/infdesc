An increasing sequence never exceeds its limit, as proved in *Below the limit*.

## Usage
```
le_limit_of_monotone s L hmono h n : s n ≤ L
```
for `hmono : ∀ m n, m ≤ n → s m ≤ s n` and `h : ConvergesTo s L`.
