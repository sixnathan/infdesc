Closes any goal when the hypotheses contain an obvious contradiction.

## Usage

```
contradiction
```

It succeeds if it finds, among the hypotheses, for example

- some `hp : p` together with `hnp : ¬p`,
- a hypothesis `h : False`,
- a hypothesis like `h : a ≠ a`.

## Example

```
example (p q : Prop) (hp : p) (hnp : ¬p) : q := by
  contradiction
```

## Notes

It does no reasoning beyond looking. If the contradiction takes work to reach, use `exfalso`
or `by_contra` and derive `False` yourself.
