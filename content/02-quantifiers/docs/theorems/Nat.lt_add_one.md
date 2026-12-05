Every natural number is less than its successor: `Nat.lt_add_one n : n < n + 1`.

## Statement

```
theorem Nat.lt_add_one (n : ℕ) : n < n + 1
```

## Example

```
example (n : Nat) : ∃ m : Nat, n < m := by
  use n + 1
  exact Nat.lt_add_one n
```
