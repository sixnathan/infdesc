Splits a goal built from parts, such as `p ∧ q` or `p ↔ q`, into one goal per part.

## Usage
```
constructor    -- p ∧ q gives goals p and q; p ↔ q gives p → q and q → p
```

## Example
```
constructor
· exact hp
· exact hq
```
Type `\.` for the `·` that focuses each new goal.

## Notes
- With both parts at hand, `exact ⟨hp, hq⟩` does the same in one step.
