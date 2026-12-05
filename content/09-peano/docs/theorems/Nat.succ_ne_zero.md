`Nat.succ_ne_zero n : n + 1 ≠ 0`: zero is not the successor of any natural number.

One of Peano's axioms. As `≠` means "implies `False`", `Nat.succ_ne_zero n h` is a proof of
`False` whenever `h : n + 1 = 0`. For `h : 0 = n + 1`, use `h.symm`.
