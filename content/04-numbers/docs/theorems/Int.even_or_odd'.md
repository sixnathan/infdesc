Every integer is even or odd, with an explicit witness: `∃ k, n = 2 * k ∨ n = 2 * k + 1`.

## Statement

```
theorem Int.even_or_odd' (n : ℤ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1
```

## Example

```
example (n : ℤ) : 2 ∣ n ∨ 2 ∣ n + 1 := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · left
    use k
  · right
    use k + 1
    rw [hk]
    ring
```
