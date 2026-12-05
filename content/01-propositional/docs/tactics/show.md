Restates the goal in a form that is equal to it by definition.

## Usage

```
show ¬p → False             -- when the goal is ¬¬p
```

Lean checks that the new statement means the same as the old goal (they must agree by
unfolding definitions), and then displays it in the new form.

## Uses

- To reveal hidden structure, e.g. `¬p` is `p → False`.
- To document the proof: `show q` before a block makes clear what the block proves.
- When there are several goals, `show` can also pick out the goal that matches.
