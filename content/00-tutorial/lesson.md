## The idea

A proof on paper is a chain of reasons that convinces a reader. A proof in Lean is the same chain,
written so precisely that a computer can check every link. You do not have to trust yourself, or
the reader: Lean either accepts the proof or tells you exactly where it fails.

You write the proof step by step, and after each step Lean shows what is left to prove. This
page explains the pieces you will see on every level.

## Statements

Every level is a *theorem*: a statement to prove. A statement has three parts.

```
theorem modus_ponens (P Q : Prop) (hp : P) (hpq : P → Q) : Q
```

- The *name*, here `modus_ponens`. It only labels the theorem.
- The *hypotheses*, each in brackets. `P Q : Prop` says that `P` and `Q` are *propositions*:
  statements that are either true or false, like "it is raining" or "$2 + 2 = 5$". `hp : P` says
  that `hp` is a proof of `P`, so you may take `P` as given. `hpq : P → Q` is a proof of "if
  $P$ then $Q$".
- After the last colon, the *goal*: what you must prove, here `Q`.

On paper this reads: "Let $P$ and $Q$ be propositions. Suppose $P$, and suppose $P \Rightarrow Q$.
Then $Q$." The pattern `name : what it is` runs through all of Lean. To the left of the colon is a
name; to the right, what that name stands for.

## Goals and hypotheses

The *Goals* panel shows the current state of a proof:

```
P Q : Prop
hp : P
hpq : P → Q
⊢ Q
```

Everything above the turnstile `⊢` is what you have; the single line below it is what you must
show. Read `⊢` as "show". A proof is finished when no goal is left, and the panel then says so.

Some steps leave more than one goal. The panel lists them all, and you work on the first one;
when it is closed, the next moves up.

## Tactics

A *tactic* is an instruction that changes the goal. You write one per line, and after each one
the panel changes. This world teaches three.

**`exact`.** If you already have a proof of the goal, `exact` hands it over and closes the goal.
With `hp : P` and the goal `P`, `exact hp` finishes.

**Implications as functions.** A proof of $P \Rightarrow Q$ behaves like a function in algebra:
give it a proof of $P$ and it returns a proof of $Q$. Lean writes function application with a
space instead of brackets, so where algebra writes $f(x)$, Lean writes `f x`. With
`hpq : P → Q` and `hp : P`, the term `hpq hp` is a proof of `Q`, and `exact hpq hp` closes the
goal `Q`. This is the rule logicians call *modus ponens*. Brackets group inner applications,
exactly as in $g(f(x))$: Lean writes `g (f x)`.

**`intro`.** To prove $P \Rightarrow Q$ on paper, you write "suppose $P$" and then prove $Q$.
`intro hp` does the same: it moves `P` above the line under the name `hp` and leaves `Q` as the
goal. Arrows group to the right, so `P → Q → R` means `P → (Q → R)`, "if $P$ and $Q$, then
$R$". `intro hp hq` assumes both at once.

**`apply`.** Sometimes it is easier to work backwards. If the goal is `Q` and you have
`hpq : P → Q`, then `apply hpq` changes the goal to `P`: to prove $Q$ it is enough to prove $P$.
If the implication has two premises, as in `h : P → Q → R`, then `apply h` leaves two goals, `P`
and `Q`.

**Example.** Suppose $P$, $P \Rightarrow Q$ and $Q \Rightarrow R$; show $R$. Backwards: since
$Q \Rightarrow R$, it suffices to show $Q$; since $P \Rightarrow Q$, it suffices to show $P$; and
$P$ is given. Forwards: from $P$ we get $Q$, and from $Q$ we get $R$. In Lean the first is
`apply hqr`, `apply hpq`, `exact hp`; the second is `exact hqr (hpq hp)`.

## Errors

A wrong step is not a disaster. Lean marks it in red and explains in the *Messages* panel. The
messages you will see most often:

- *Type mismatch.* You gave a proof of one thing where another was needed. The message shows
  both: "`hq` has type `Q` but is expected to have type `P`". Compare them and look for a
  hypothesis that fits.
- *Application type mismatch.* A function got the wrong input, as in `hqr hp` when `hqr` needs a
  proof of `Q` and `hp` proves `P`.
- *Unknown identifier.* The name does not exist. Names are case-sensitive: `hP` is not `hp`.
- *Unsolved goals.* The proof stopped while goals were still open. The message lists them.

**Careful.** A hypothesis that looks useful may not be. With $Q \Rightarrow R$ you cannot get $R$
unless you also have $Q$. Before using an implication, check that you can supply what it needs.

## Typing symbols

Lean uses symbols such as →, ∧, ∨, ¬ and ⊢. You type them with a backslash and a short name, and
the editor replaces it as you type: `\to` (or `\r`) gives →, `\and` gives ∧, `\or` gives ∨,
`\not` gives ¬. Subscripts come from `\1`, `\2`, …, so `h\1` becomes `h₁`. For → you may also
type `->`.

> Text after `--` on a line is a comment: Lean ignores it.

## Try on paper

1. Let $P$, $Q$, $R$ be propositions. Show that if $P \Rightarrow Q$ and $Q \Rightarrow R$, then
   $P \Rightarrow R$.
2. Show that $P \Rightarrow (Q \Rightarrow P)$ holds for all propositions $P$ and $Q$. Why is the
   assumption $Q$ never used?
3. Show that if $P \Rightarrow (Q \Rightarrow R)$, then $Q \Rightarrow (P \Rightarrow R)$.
4. Suppose $P \Rightarrow Q$. Does it follow that $Q \Rightarrow P$? Give an everyday example to
   decide.
