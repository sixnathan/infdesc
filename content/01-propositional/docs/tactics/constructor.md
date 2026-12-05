Splits a goal built from parts (such as `p ∧ q` or `p ↔ q`) into one goal per part.

## Usage

```
constructor
```

- On a goal `p ∧ q`, produces two goals: `p` and `q`.
- On a goal `p ↔ q`, produces two goals: `p → q` and `q → p`.

## Example

```
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq
```

## Tips

- Use `·` (type `\.`) to focus on each new goal in turn.
- If you already have proofs of both parts, `exact ⟨hp, hq⟩` does the same in one step.
