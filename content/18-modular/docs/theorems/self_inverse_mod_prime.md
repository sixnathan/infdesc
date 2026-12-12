Modulo a prime, the only square roots of `1` are `±1` (the book's Exercise 7.3.38).

## Usage

```
self_inverse_mod_prime p x h : x = 1 ∨ x = -1
    -- x : ZMod p, h : x * x = 1, needs [Fact (Nat.Prime p)]
```
