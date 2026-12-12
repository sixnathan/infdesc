Simplifies using only steps that hold by definition: plugs arguments into `fun`s, unfolds `∘` and
`id`.

## Usage
```
dsimp               -- (fun x ↦ 2 * x) 5 becomes 2 * 5
dsimp at h          -- in hypothesis h
dsimp only [foo]    -- unfold foo and nothing else
```

## Notes
- "dsimp made no progress": there was nothing to unfold.
- It can't use lemmas such as `x + 0 = x`. Use `simp` or `ring` for those.
