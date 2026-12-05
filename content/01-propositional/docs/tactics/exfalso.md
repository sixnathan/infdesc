Changes any goal into `False` (from a contradiction, anything follows).

## Usage

```
exfalso
```

## Example

```
example (p q : Prop) (hp : p) (hnp : ¬p) : q := by
  exfalso
  exact hnp hp
```

## Notes

This is the logical axiom "from ⊥, conclude anything". Only use it when your hypotheses really
are contradictory: after `exfalso` the original goal is gone.
