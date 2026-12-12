The natural numbers below `n`: the standard `n`-element set `{0, 1, …, n - 1}`.

## Usage

```
Fin n
Fintype.card_fin n : Fintype.card (Fin n) = n
```

## Notes

- It plays the role of the book's `[n] = {1, …, n}`, counted from `0`.
- An element is a number `i` with a proof `h : i < n`, written `⟨i, h⟩`.
- A finite set `X` has size `n` when there is a bijection `Fin n → X`.
