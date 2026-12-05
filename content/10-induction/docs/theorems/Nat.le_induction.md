Induction starting from a base `m` other than `0`.

If `hn : m ≤ n`, then

    induction n, hn using Nat.le_induction with
    | base => ...           -- the statement for m
    | succ k hk ih => ...   -- hk : m ≤ k, ih : statement for k; goal: statement for k + 1
