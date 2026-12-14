## The idea

Mathematics is full of ways of comparing two things: $a \le b$, $a = b$, $a \mid b$,
$A \subseteq B$, "$a$ and $b$ have the same remainder mod $3$". Each one takes a pair of objects and
answers yes or no. A *relation* is the general notion behind all of them (Book, Section 5.1). Once
we have the general notion, we can ask which properties a relation has, and those properties
(reflexive, symmetric, transitive, and a few more) decide what kind of structure it is: an
equivalence relation, which sorts things into classes, or an order, which ranks them.

## Relations

**Definition.** A *relation* on a set $X$ is a rule $R$ that, for each pair $x, y \in X$, says
whether $x$ is related to $y$, written $x \,R\, y$ or $R(x, y)$. Formally, a relation is
determined by its *graph*, the set of pairs $\{(x, y) \in X \times X : x \,R\, y\}$; two
relations with the same graph are the same relation.

More generally, a relation from $X$ to $Y$ relates elements of $X$ to elements of $Y$. A function
$f : X \to Y$ gives one, its graph: $x$ is related to $y$ when $f(x) = y$. The relations that arise
this way are exactly those in which each $x \in X$ is related to exactly one $y \in Y$.

Some relations on $\mathbb{Z}$ to keep in mind: $=$, $\le$, $<$, $\ne$, and divisibility, where
$a \mid b$ means $b = ak$ for some $k \in \mathbb{Z}$.

## Properties of relations

Let $R$ be a relation on $X$.

**Definition.** $R$ is *reflexive* if $x \,R\, x$ for all $x \in X$.

**Definition.** $R$ is *irreflexive* if $x \,R\, x$ for no $x \in X$.

**Definition.** $R$ is *symmetric* if for all $x, y \in X$, $x \,R\, y$ implies $y \,R\, x$.

**Definition.** $R$ is *antisymmetric* if for all $x, y \in X$, $x \,R\, y$ and $y \,R\, x$ together imply $x = y$.

**Definition.** $R$ is *transitive* if for all $x, y, z \in X$, $x \,R\, y$ and $y \,R\, z$ together imply $x \,R\, z$.

| relation on $\mathbb{Z}$ | reflexive | irreflexive | symmetric | antisymmetric | transitive |
|---|---|---|---|---|---|
| $a = b$ | yes | no | yes | yes | yes |
| $a \le b$ | yes | no | no | yes | yes |
| $a < b$ | no | yes | no | yes | yes |
| $a \ne b$ | no | yes | yes | no | no |
| $a \mid b$ | yes | no | no | no | yes |

Each property is a universal statement, so the two kinds of proof look very different. To *prove*
a property, take arbitrary elements, assume the hypotheses, and derive the conclusion. To
*disprove* it, one concrete counterexample is enough: for "$\le$ is not symmetric", $0 \le 1$ but
$1 \not\le 0$.

## Worked examples

**Example.** Divisibility on $\mathbb{Z}$ is reflexive and transitive.

Reflexive: $a = a \cdot 1$, so $a \mid a$. Transitive: if $a \mid b$ and $b \mid c$, write $b = ak$ and
$c = bl$. Then $c = (ak)l = a(kl)$, so $a \mid c$. The point is to unpack each hypothesis into
its witness, then build the witness for the conclusion from them.

**Example.** Divisibility is antisymmetric on $\mathbb{N}$ but not on $\mathbb{Z}$.

On $\mathbb{Z}$: $2 \mid -2$ and $-2 \mid 2$, yet $2 \ne -2$. On $\mathbb{N}$: if $a \mid b$ and
$b \mid a$ and $b \ne 0$, then $a \le b$ and $b \le a$ (a positive multiple of $a$ is at least $a$), so
$a = b$; and if $b = 0$, then $b \mid a$ forces $a = 0$. The same rule can have different properties
on different sets.

**Example.** The relation $a \sim b \iff a \le b + 1$ on $\mathbb{Z}$ is reflexive, but neither
symmetric nor transitive.

Reflexive, since $a \le a + 1$. Not symmetric: $0 \sim 5$ but $5 \not\sim 0$. Not transitive:
$2 \sim 1$ and $1 \sim 0$, but $2 \not\sim 0$. Closeness relations typically fail transitivity, because small
gaps add up to a large one.

## How the properties interact

**Theorem.** If $R$ is symmetric and antisymmetric, then $x \,R\, y$ implies $x = y$.

**Proof.** If $x \,R\, y$ then $y \,R\, x$ by symmetry, so $x = y$ by antisymmetry.

**Theorem.** If $R$ is irreflexive and transitive, then $R$ is antisymmetric.

**Proof.** Suppose $x \,R\, y$ and $y \,R\, x$. By transitivity $x \,R\, x$,
contradicting irreflexivity. So the hypothesis "$x \,R\, y$ and $y \,R\, x$" never holds,
and the implication is *vacuously* true.

**Theorem.** If $R$ is symmetric and transitive and every $x$ is related to some $y$, then $R$ is
reflexive.

**Proof.** Given $x$, pick $y$ with $x \,R\, y$. By symmetry $y \,R\, x$, and by
transitivity $x \,R\, x$.

The extra hypothesis cannot be dropped: the empty relation on a nonempty set (nothing related to
anything) is symmetric and transitive, vacuously, but not reflexive.

Relations that are reflexive, symmetric and transitive are *equivalence relations*; those that are
reflexive, antisymmetric and transitive are *partial orders*. Both come next.

## Common mistakes

**Careful.** "Not reflexive" is not "irreflexive". Not reflexive means *some* $x$ fails
$x \,R\, x$; irreflexive means *every* $x$ does. On $\mathbb{Z}$, the relation $xy = 1$ relates
$1$ to itself but not $2$, so it is neither.

**Careful.** "Antisymmetric" is not "not symmetric". Equality is both symmetric and antisymmetric;
$\ne$ is neither.

**Careful.** Symmetry is a conditional. A symmetric relation need not relate anything: it only says
*if* $x \,R\, y$ *then* $y \,R\, x$. Similarly, a counterexample to transitivity needs
$x \,R\, y$ and $y \,R\, z$ both true and $x \,R\, z$ false; the elements need not
be distinct, as $0 \ne 1$, $1 \ne 0$, $0 = 0$ shows for $\ne$.

> In Lean, a relation on `X` is a function `X → X → Prop`: give it two elements and it returns a proposition.

## Try on paper

1. For each relation on $\mathbb{Z}$, decide which of the five properties it has: $a \equiv b$ (mod $3$); $a + b$ even; $a + b$ odd; $|a - b| \le 1$.
2. Prove that $\subseteq$ on the subsets of a set $X$ is reflexive, antisymmetric and transitive.
3. Give a relation on $\{1, 2, 3\}$ that is symmetric and transitive but not reflexive.
4. How many relations on a set with $n$ elements are there? How many are reflexive? Symmetric?
5. Prove that a relation that is irreflexive and transitive cannot have $x \,R\, y$ and $y \,R\, x$ for any $x, y$.
6. Find the flaw: "Symmetry and transitivity imply reflexivity: from $x \,R\, y$ we get $y \,R\, x$, so $x \,R\, x$."
