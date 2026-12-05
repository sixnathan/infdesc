`n !` (or `Nat.factorial n`): the product $1 \cdot 2 \cdots n$, with $0! = 1$.

Defined by recursion: `0 ! = 1` and `(n + 1) ! = (n + 1) * n !` (`Nat.factorial_zero`,
`Nat.factorial_succ`). The notation needs `open Nat` and a space before `!`.
