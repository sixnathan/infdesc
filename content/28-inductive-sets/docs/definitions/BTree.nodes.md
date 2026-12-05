`t.nodes` is the number of internal nodes of the tree `t` (leaves are not counted).

    def nodes : BTree → ℕ
      | leaf => 0
      | node l r => nodes l + nodes r + 1
