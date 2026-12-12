Restates the goal in a form that is equal to it by definition.

## Usage
```
show ¬p → False    -- when the goal is ¬¬p
```

## Notes
- It reveals hidden structure, since `¬p` is `p → False`.
- It documents the proof: `show q` says what the next block proves.
- With several goals, `show` picks the one that matches.
