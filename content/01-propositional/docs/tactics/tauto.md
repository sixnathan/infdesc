Proves goals that follow from the hypotheses by propositional logic alone.

## Usage

```
tauto
```

`tauto` breaks apart ∧, ∨, →, ¬ and ↔ in the hypotheses and the goal, tries every case, and
closes the goal if each case is settled. It is the Lean counterpart of checking a truth table.

## Example

```
example (p q : Prop) : ((p → q) → p) → p := by
  tauto
```

## Limits

It knows nothing about numbers and very little about ∀ and ∃. Some levels disable it so that
you practise the steps by hand.
