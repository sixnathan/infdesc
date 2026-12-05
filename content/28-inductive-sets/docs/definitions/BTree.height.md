`t.height` is the length of a longest path from the root of `t` down to a leaf.

    def height : BTree → ℕ
      | leaf => 0
      | node l r => max (height l) (height r) + 1
