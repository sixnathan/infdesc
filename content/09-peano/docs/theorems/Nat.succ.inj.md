`Nat.succ.inj : m + 1 = n + 1 → m = n`: the successor function is injective.

One of Peano's axioms. Given `h : m + 1 = n + 1`, `Nat.succ.inj h : m = n`. Lean recognises
numerals as successors, so `Nat.succ.inj` also works on `h : 3 = 5`, giving `2 = 4`.
