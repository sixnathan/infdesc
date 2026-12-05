Proves a disjunction `p ∨ q` by proving its left side `p`.

## Usage

```
left
```

Changes the goal `p ∨ q` into `p`.

## Example

```
example (p q : Prop) (hp : p) : p ∨ q := by
  left
  exact hp
```

## Warning

Once you choose a side you must prove it. If the left side is false, `left` leads to a dead
end. See also `right`.
