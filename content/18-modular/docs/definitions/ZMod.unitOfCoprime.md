The class of a natural number `a` coprime to `n`, as a unit of `ZMod n`.

## Usage

```
ZMod.unitOfCoprime a h : (ZMod n)ˣ       -- h : Nat.Coprime a n
ZMod.coe_unitOfCoprime a h : (ZMod.unitOfCoprime a h : ZMod n) = a
```
