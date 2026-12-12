`α ≃ β` is the type of bijections from `α` to `β`, packaged with their inverses.

## Usage
```
Equiv.ofBijective f hf   -- from a bijective f
e.symm                   -- β ≃ α
e.trans e'               -- α ≃ γ, from e' : β ≃ γ
Equiv.sumComm α β        -- α ⊕ β ≃ β ⊕ α
```
Type `\equiv` for ≃.
