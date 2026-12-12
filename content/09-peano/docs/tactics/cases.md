Splits into cases by how a value was built: a natural number is `0` or `m + 1`.

## Usage
```
cases n with
| zero => ...      -- n is 0
| succ m => ...    -- n is m + 1
cases h with       -- h : P ∨ Q
| inl hp => ...
| inr hq => ...
```

## Notes
- Without `with`, `cases n` picks the names for you.
- `rcases n with _ | m` does the same with a pattern.
- `cases` gives no induction hypothesis. If the `succ` case needs the statement for `m`, use `induction`.
