Splits into cases by how something was built. A natural number is `0` or `m + 1`.

Use it when zero needs a separate argument. If you need the statement for `m` as well, use `induction`.

## Example
```example
n : ℕ
⊢ n = 0 ∨ 0 < n
---
cases n with
| zero =>
  -- goal: 0 = 0 ∨ 0 < 0
  left
  rfl
| succ m =>
  -- goal: m + 1 = 0 ∨ 0 < m + 1
  right
  omega
---
done
```

## Other forms
```
-- h : P ∨ Q
cases h with
| inl hp => ...
| inr hq => ...
```
