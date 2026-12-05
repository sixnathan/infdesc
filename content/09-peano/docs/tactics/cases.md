Split a goal into cases according to how a value was built, e.g. a natural number is `0` or `m + 1`.

**Usage.** For a natural number `n`:

    cases n with
    | zero => ...      -- here n has been replaced by 0
    | succ m => ...    -- here n has been replaced by m + 1

Each branch is an ordinary tactic proof. Without the `with` part, `cases n` makes two goals and
picks names for you.

**Other types.** `cases` works on anything built from a list of alternatives. On a hypothesis
`h : P ∨ Q` it gives a case with `h : P` and a case with `h : Q`:

    cases h with
    | inl hp => ...
    | inr hq => ...

**Compare.** `rcases` does the same job with pattern syntax, `rcases n with _ | m`, and can take
apart nested structure in one go. Use whichever reads better.

**Common mistake.** `cases` gives you no induction hypothesis. If the `succ` case needs the
statement for `m`, use `induction` instead.
