`t.mirror` is the mirror image of `t`, with left and right swapped at every node.

    def mirror : BTree → BTree
      | leaf => leaf
      | node l r => node (mirror r) (mirror l)
