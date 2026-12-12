The scratch work for $\frac{1}{n+1} \to 0$, proved in *Shrinking fractions*.

## Usage
```
one_div_add_one_lt ε N n hε hN hn : 1 / ((n : ℝ) + 1) < ε
```
for `hε : 0 < ε`, `hN : 1 / ε < N` and `hn : N ≤ n`. Get `N` from `exists_nat_gt (1 / ε)`.
