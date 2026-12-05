`{x : α // p x}` is the subtype of elements of `α` satisfying `p`.

An element is a pair `⟨x, h⟩` of some `x : α` and a proof `h : p x`. Two elements are equal when
their underlying values are equal: the tactic `ext` reduces `⟨x, h⟩ = ⟨y, h'⟩` to `x = y`.

A set `s : Set α`, used where a type is expected (as in `#s`), becomes the subtype
`{x : α // x ∈ s}`.
