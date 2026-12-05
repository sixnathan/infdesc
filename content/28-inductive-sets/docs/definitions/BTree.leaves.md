`t.leaves` is the number of leaves of the tree `t`.

    def leaves : BTree → ℕ
      | leaf => 1
      | node l r => leaves l + leaves r

`rw [BTree.leaves]` unfolds one step of the definition.
