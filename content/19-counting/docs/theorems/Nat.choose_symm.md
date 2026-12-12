Symmetry: choosing the `k` elements you take is choosing the `n - k` you leave.

## Usage
```
Nat.choose_symm : k ≤ n → n.choose (n - k) = n.choose k
have h := Nat.choose_symm (show 2 ≤ 7 by norm_num)   -- h : Nat.choose 7 (7 - 2) = Nat.choose 7 2
```
