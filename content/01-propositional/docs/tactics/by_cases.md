Splits the proof into the case where a proposition holds and the case where it does not.

## Usage

```
by_cases h : p
```

Produces two goals: the first with `h : p`, the second with `h : ¬p`.

## Example

```
example (p q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := by
  by_cases hp : p
  · exact h1 hp
  · exact h2 hp
```

## Notes

This is the law of excluded middle: every proposition is either true or false. You can split
on any proposition, even one that appears nowhere in your hypotheses.
