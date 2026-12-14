## The idea

Mathematics constantly treats different things as "the same for present purposes". Two integers
with the same remainder on division by $3$ behave alike in any question about divisibility by $3$.
The fractions $\frac{1}{2}$ and $\frac{2}{4}$ are written differently but name the same number. Two
students born in the same month are alike if all you care about is birthday month. An *equivalence
relation* is the precise notion of "the same in some respect", and its *equivalence classes* are
the bundles of things that are the same. Passing from elements to classes, forgetting exactly the
differences you decided not to care about, is one of the most common constructions in pure
mathematics (Book, Section 5.2).

## Definitions

**Definition.** A relation $\sim$ on a set $X$ is an *equivalence relation* if it is

- *reflexive*: $x \sim x$ for every $x \in X$;
- *symmetric*: if $x \sim y$ then $y \sim x$;
- *transitive*: if $x \sim y$ and $y \sim z$ then $x \sim z$.

**Definition.** Let $n \in \mathbb{Z}$. Integers $a$ and $b$ are *congruent modulo $n$*, written
$a \equiv b$ (mod $n$), if $n \mid b - a$. For example $7 \equiv 1$ (mod $3$), since
$1 - 7 = 3 \cdot (-2)$.

**Definition.** If $\sim$ is an equivalence relation on $X$ and $a \in X$, the *equivalence class*
of $a$ is $[a] = \{x \in X : x \sim a\}$. The set of all equivalence classes is the *quotient*
$X/{\sim}$, and the function $q : X \to X/{\sim}$ with $q(a) = [a]$ is the *quotient map*. Any
element of a class is called a *representative* of it.

**Definition.** A *partition* of $X$ is a set $P$ of nonempty subsets of $X$ (the *blocks*) such
that every element of $X$ lies in exactly one block.

## Key results

**Theorem.** Congruence modulo $n$ is an equivalence relation on $\mathbb{Z}$.

**Proof.** Reflexive: $a - a = n \cdot 0$. Symmetric: if $a - b = nk$ then $b - a = n(-k)$.
Transitive: if $a - b = nk$ and $b - c = n\ell$, then $a - c = (a - b) + (b - c) = n(k + \ell)$.
Each property comes down to the fact that the multiples of $n$ contain $0$ and are closed under
negation and addition.

**Theorem.** For any function $f : X \to Y$, the relation $x \sim y \iff f(x) = f(y)$ is an
equivalence relation, the *kernel* of $f$.

**Proof.** It inherits reflexivity, symmetry and transitivity from equality in $Y$.

This example is more general than it looks: every equivalence relation is the kernel of its own
quotient map, because $q(a) = q(b)$ exactly when $a \sim b$, as the next theorem shows.

**Theorem.** Let $\sim$ be an equivalence relation on $X$ and $a, b \in X$. Then
$[a] = [b]$ if and only if $a \sim b$.

**Proof.** Suppose $a \sim b$. If $x \in [a]$ then $x \sim a$ and $a \sim b$, so $x \sim b$ by
transitivity, so $x \in [b]$. If $x \in [b]$ then $x \sim b$, and $b \sim a$ by symmetry, so
$x \sim a$. Hence $[a] = [b]$. Conversely, suppose $[a] = [b]$. By reflexivity $a \in [a]$, so
$a \in [b]$, which says $a \sim b$.

Notice the role of each axiom: reflexivity guarantees every element lies in its own class,
transitivity and symmetry make the class independent of which representative you name.

**Theorem.** Two equivalence classes are either equal or disjoint.

**Proof.** Suppose $x \in [a] \cap [b]$. Then $x \sim a$ and $x \sim b$, so $a \sim x$ by symmetry
and $a \sim b$ by transitivity. By the previous theorem, $[a] = [b]$.

So the classes of an equivalence relation form a partition of $X$: each is nonempty (it contains
its representative), they cover $X$, and distinct ones do not overlap. The converse also holds.

**Theorem.** If $P$ is a partition of $X$, then "$x$ and $y$ lie in a common block" is an
equivalence relation on $X$, whose equivalence classes are exactly the blocks of $P$.

**Proof.** Reflexive, since every $x$ lies in some block. Symmetric, since the condition does not
care about order. Transitive: if $x, y \in A$ and $y, z \in B$ with $A, B \in P$, then $A$ and $B$
share $y$, so $A = B$ and $x, z$ lie in the common block $A$.

Equivalence relations and partitions are therefore two descriptions of the same structure.

## Worked examples

**Example.** Modulo $3$ there are exactly three classes:
$[0] = \{\ldots, -3, 0, 3, 6, \ldots\}$, $[1] = \{\ldots, -2, 1, 4, 7, \ldots\}$ and
$[2] = \{\ldots, -1, 2, 5, 8, \ldots\}$. Every integer has remainder $0$, $1$ or $2$ on division by
$3$, and $a \equiv r$ (mod $3$) when $r$ is its remainder, so these cover $\mathbb{Z}$. They are
distinct because no two of $0, 1, 2$ differ by a multiple of $3$. In the quotient
$\mathbb{Z}/{\equiv}$, usually written $\mathbb{Z}/3\mathbb{Z}$, the equation $[7] = [1]$ is true.

**Example.** On pairs $(a, b)$ of integers with $b \ne 0$, set $(a, b) \sim (c, d)$ if $ad = bc$.
Reflexivity and symmetry are immediate. For transitivity, suppose $ad = bc$ and $cf = de$ with
$d \ne 0$. Then $d(af) = (ad)f = b(cf) = b(de) = d(be)$, and cancelling the nonzero factor $d$ gives
$af = be$. The class of $(1, 2)$ is $\{(1, 2), (2, 4), (-3, -6), \ldots\}$, and the rationals can be
*defined* as the quotient: the number $\frac{1}{2}$ is this class. The nonzero denominator is
essential: if $(0, 0)$ were allowed, every pair would be related to it and transitivity would fail.

**Example.** On $\mathbb{R}$, let $x \sim y$ if $|x - y| \le 1$. It is reflexive and symmetric but
not transitive: $0 \sim 1$ and $1 \sim 2$, but $0 \not\sim 2$. "Close to" is not an equivalence
relation, and there is no sensible partition into "classes of nearby numbers".

## Common mistakes

**Careful.** To prove a relation is an equivalence relation you must prove all three properties
for *arbitrary* elements. Checking a few examples proves nothing; one counterexample disproves it.

**Careful.** Symmetry and transitivity do not imply reflexivity. The tempting argument "from
$x \sim y$ get $y \sim x$, then $x \sim x$ by transitivity" assumes some $y$ with $x \sim y$ exists.
The empty relation on a nonempty set is symmetric and transitive but not reflexive.

**Careful.** When defining a function on a quotient by a formula in a representative, such as
$[a] \mapsto [a^2]$ on $\mathbb{Z}/3\mathbb{Z}$, you must check it is *well defined*: if
$[a] = [b]$ the formula must give the same answer. The formula $[a] \mapsto a$ is not a function
on classes at all.

> In Lean, the class of $a$ in a quotient is written `⟦a⟧`, and `Quotient.sound` and
> `Quotient.exact` are the two directions of "$[a] = [b]$ iff $a \sim b$".

## Try on paper

1. Show that $a \sim b \iff a^2 = b^2$ is an equivalence relation on $\mathbb{Z}$, and describe its
   classes.
2. Find all equivalence classes of congruence modulo $5$, and decide whether $[13] = [-7]$.
3. On $\mathbb{Z}$, let $a \sim b$ if $a - b$ is even. Show this is an equivalence relation. What
   is the partition it produces?
4. Give a relation on $\{1, 2, 3\}$ that is reflexive and symmetric but not transitive, and one
   that is reflexive and transitive but not symmetric.
5. Prove that $[a] \mapsto [a^2]$ is a well-defined function from the classes modulo $n$ to
   themselves. Is $[a] \mapsto [2^a]$, for $a \ge 0$, well defined modulo $3$?
6. How many equivalence relations are there on a set with $3$ elements? (Count partitions.)
