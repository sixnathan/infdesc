## The idea

How do you know that a classroom has as many chairs as students, without counting either? Ask
everyone to sit down. If every student has a chair and no chair is empty, the numbers agree. The
pairing is more basic than counting, and unlike counting it still makes sense for infinite sets.
Taking it as the *definition* of "same size" leads to surprises: an infinite set can be the same
size as part of itself, and yet not all infinite sets are the same size (Book, §10.1).

## Definitions

**Definition.** Sets $X$ and $Y$ have the *same cardinality*, written $|X| = |Y|$, if there is a
bijection $X \to Y$. We write $|X| \le |Y|$ if there is an injection $X \to Y$, and $|X| < |Y|$ if
$|X| \le |Y|$ but $|X| \ne |Y|$.

Read $|X| \le |Y|$ as "$X$ fits inside $Y$": an injection copies $X$ faithfully onto part of $Y$.
The notation is suggestive, but the properties it suggests must be proved, not assumed.

"Same cardinality" behaves like equality. Every set is in bijection with itself (the identity). If
$f : X \to Y$ is a bijection, so is its inverse $f^{-1} : Y \to X$. And a composite of bijections
is a bijection. So it is reflexive, symmetric and transitive. Likewise $\le$ is reflexive and
transitive, because identities and composites of injections are injective. Some useful sources of
inequalities:

- If $A \subseteq X$ then $|A| \le |X|$: the inclusion $a \mapsto a$ is injective.
- If there is a surjection $g : X \to Y$, then $|Y| \le |X|$:
  choose for each $y$ one $x$ with $g(x) = y$; this choice is an injection $Y \to X$. For infinite
  sets the choosing needs the axiom of choice.

> Mathlib attaches to each type `α` a cardinal `#α`, so cardinalities can be compared with $=$ and $\le$ directly.

## Key results

**Theorem (Cantor–Schröder–Bernstein).** If there are injections $f : X \to Y$ and $g : Y \to X$,
then there is a bijection $X \to Y$. In other words, $|X| \le |Y|$ and $|Y| \le |X|$ imply
$|X| = |Y|$.

For finite sets this is obvious from counting. For infinite sets it is a genuine theorem, and the
bijection is usually *neither* $f$ nor $g^{-1}$.

**Proof sketch.** Start from any element and trace it backwards: an $x \in X$ may be $g(y)$ for a
unique $y$ (as $g$ is injective), that $y$ may be $f(x')$ for a unique $x'$, and so on. Each
backward chain either stops in $X$ (at an element not in the image of $g$), stops in $Y$, or goes on
forever. Define $h(x) = f(x)$ if the chain of $x$ stops in $X$ or never stops, and $h(x) = g^{-1}(x)$
if it stops in $Y$. Checking that $h$ is a bijection is a case analysis on the three kinds of chain.

The theorem is the main tool for proving equal cardinality, because injections are easy to find and
bijections are not.

**Strategy.** To prove $|X| = |Y|$, find an injection $X \to Y$ and an injection $Y \to X$.

**Theorem (Cantor).** For every set $X$, $|X| < |\mathcal{P}(X)|$, where $\mathcal{P}(X)$ is the
power set of $X$.

**Proof.** The map $x \mapsto \{x\}$ is an injection, so $|X| \le |\mathcal{P}(X)|$. It remains to show
that no function $f : X \to \mathcal{P}(X)$ is surjective. Given $f$, consider
$$D = \{x \in X : x \notin f(x)\}.$$
If $D = f(d)$ for some $d$, then $d \in D$ iff $d \notin f(d)$ iff $d \notin D$, which is absurd. So
$D$ is not in the image of $f$. This is a *diagonal argument*: $D$ differs from each $f(x)$ at the
element $x$.

Consequently there is no injection $\mathcal{P}(X) \to X$ either: by Schröder–Bernstein it would make
$|X| = |\mathcal{P}(X)|$. Applied repeatedly, Cantor's theorem gives an endless tower
$|\mathbb{N}| < |\mathcal{P}(\mathbb{N})| < |\mathcal{P}(\mathcal{P}(\mathbb{N}))| < \cdots$ of infinite sizes.

A subset of $X$ is the same as a choice of "in" or "out" for each element, that is, a function
$X \to \{0, 1\}$. That is why the cardinality of $\mathcal{P}(X)$ is written $2^{|X|}$; for finite $X$
with $n$ elements it is $2^n$, and Cantor's theorem generalises the inequality $n < 2^n$.

## Worked examples

**Example (Hilbert's hotel).** $|\mathbb{N}| = |\{n \in \mathbb{N} : n > 0\}|$. The map
$n \mapsto n + 1$ is injective ($m + 1 = n + 1$ gives $m = n$) and surjective onto the positive
naturals (the preimage of $m > 0$ is $m - 1$). So $\mathbb{N}$ has the same size as a proper subset of
itself. No finite set does: this property, being *Dedekind-infinite*, is one way to define infinity.

**Example.** $|\mathbb{Z}| = |\mathbb{N}|$. The inclusion $\mathbb{N} \to \mathbb{Z}$ is injective. In the
other direction, $z \mapsto (\max(z, 0), \max(-z, 0))$ is an injection $\mathbb{Z} \to \mathbb{N} \times \mathbb{N}$
(it records the positive part and the negative part, and $z$ is their difference), and
$\mathbb{N} \times \mathbb{N}$ injects into $\mathbb{N}$, for example by $(a, b) \mapsto 2^a 3^b$, by unique
factorisation. Composing gives an injection $\mathbb{Z} \to \mathbb{N}$, and Schröder–Bernstein finishes.
An explicit bijection also exists ($0, 1, -1, 2, -2, \dots$), but the injections took no cleverness.

**Example.** If $Y$ is nonempty, $|X| \le |X \times Y|$. Fix $b \in Y$; then $x \mapsto (x, b)$ is
injective. Equivalently, the projection $(x, y) \mapsto x$ is a surjection $X \times Y \to X$.

## Common mistakes

**Careful.** An injection $X \to Y$ that is not surjective does *not* show $|X| < |Y|$. The map
$n \mapsto 2n$ from $\mathbb{N}$ to $\mathbb{N}$ misses every odd number, yet $|\mathbb{N}| = |\mathbb{N}|$. To
prove $|X| < |Y|$ you must rule out *every* bijection, as Cantor's argument does.

**Careful.** "$A \subsetneq B$ implies $|A| < |B|$" is true only for finite sets.
$\mathbb{N} \subsetneq \mathbb{Z}$, but they have the same cardinality.

**Careful.** In a proof of $|X| = |Y|$, a function must be checked to be well defined (it lands in
$Y$), injective *and* surjective. Forgetting that $n \mapsto n + 1$ needs its outputs in the positive
naturals, or that the preimage $m - 1$ must be a natural number, are typical gaps.

**Careful.** Cantor's theorem is about *all* functions $X \to \mathcal{P}(X)$. Showing that one
particular $f$ is not surjective proves nothing.

## Try on paper

1. Prove that $|\{2n : n \in \mathbb{N}\}| = |\mathbb{N}|$.
2. Prove that $|(0, 1)| = |(0, 2)|$ and that $|(0, 1)| = |(a, b)|$ for any reals $a < b$.
3. Use Schröder–Bernstein to prove $|[0, 1]| = |(0, 1)|$.
4. Prove that $|\mathbb{N} \times \mathbb{N}| = |\mathbb{N}|$.
5. Show that if $|A| = |B|$ then $|\mathcal{P}(A)| = |\mathcal{P}(B)|$.
6. (Harder.) Prove that the set of all functions $\mathbb{N} \to \{0, 1\}$ is uncountable, by a diagonal
   argument that does not mention power sets.
