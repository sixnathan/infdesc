`t.mirror` swaps left and right at every node of `t`.

```
def mirror : BTree → BTree
  | leaf => leaf
  | node l r => node (mirror r) (mirror l)
```

## Usage
```
rw [BTree.mirror]   -- unfolds one equation
```
