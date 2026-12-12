The definition of the totient: the size of the set of `a < n` coprime to `n`.

## Usage

```
Nat.totient_eq_card_coprime n : φ n = {a ∈ Finset.range n | n.Coprime a}.card
```
