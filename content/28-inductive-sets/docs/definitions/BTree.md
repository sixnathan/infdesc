`BTree` is the inductive type of binary trees: every tree is `leaf` or `node l r` for trees `l`, `r`.

    inductive BTree where
      | leaf : BTree
      | node : BTree → BTree → BTree

Prove things about all trees with `induction t with | leaf => ... | node l r ihl ihr => ...`.
(`BTree` is defined in this game, not in Mathlib.)
