Modulo a prime, the classes other than `0` and `-1` pair off with their inverses, so their product is `1`.

## Usage

```
prod_pairing_eq_one p : ∏ x ∈ (Finset.univ.erase (0 : ZMod p)).erase (-1), x = 1
    -- needs [Fact (Nat.Prime p)]
```
