Proves an intermediate fact and adds it to your hypotheses.

It is the Lean form of "first, note that …".

## Example
```example
p q r : Prop
hpq : p → q
hqr : q → r
hp : p
⊢ r
---
have hq : q := hpq hp
---
hq : q
⊢ r
```
After the name and `:` comes the statement, after `:=` its proof.

## Other forms
```
-- prove it with tactics
have h : x + x = 2 * x := by ring
-- no proof yet: it becomes the next goal
have h : x + x = 2 * x
```
