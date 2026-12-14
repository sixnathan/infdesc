## The idea

Once size is defined by bijections rather than by counting to the end, nothing stops us from
comparing infinite sets. The first surprise is how many infinite sets turn out to be "the same
size" as $\mathbb{N}$: the integers, pairs of natural numbers, even the rationals, which are packed
densely on the number line. The second surprise, due to Cantor, is that not every infinite set is
that small: the subsets of $\mathbb{N}$, and the real numbers, cannot be listed. Infinity comes in
different sizes (Book, Section 6.2).

## Definitions

**Definition.** A set $X$ is *countably infinite* if there is a bijection $\mathbb{N} \to X$. It
is *countable* if it is finite or countably infinite, and *uncountable* otherwise.

A bijection $f : \mathbb{N} \to X$ is a *listing* $f(0), f(1), f(2), \ldots$ of $X$ in which every
element appears exactly once. In practice the following equivalent forms are far easier to check.

**Theorem.** For a set $X$ the following are equivalent:

1. $X$ is countable;
2. there is an injection $X \to \mathbb{N}$;
3. $X$ is empty or there is a surjection $\mathbb{N} \to X$.

**Proof.** (1 ⇒ 2) A bijection to $[n]$ or from $\mathbb{N}$ gives an injection into $\mathbb{N}$.
(2 ⇒ 1) If $g : X \to \mathbb{N}$ is injective, $X$ is in bijection with the image $g[X]$, so it
suffices that every subset $S \subseteq \mathbb{N}$ is countable. If $S$ is finite we are done;
otherwise list $S$ in increasing order: $s_0$ is the least element of $S$, $s_1$ the least element
greater than $s_0$, and so on. This never stops because $S$ is infinite, and it reaches every
element of $S$ because each element has only finitely many elements of $S$ below it.
(2 ⇔ 3) Given an injection $g$ and some $x_0 \in X$, send $n$ to the unique $x$ with $g(x) = n$ if
there is one, and to $x_0$ otherwise; this is a surjection. Given a surjection $h$, send each $x$
to the *least* $n$ with $h(n) = x$; distinct $x$ get distinct $n$.

The injection form says: every element can be given its own natural-number label. The surjection
form says: the elements can be listed, repeats allowed.

## Key results

**Theorem.** Countability is preserved by:

- *subsets*: if $B$ is countable and $A \subseteq B$, then $A$ is countable;
- *injections*: if $f : A \to B$ is injective and $B$ is countable, then $A$ is countable;
- *images*: if $A$ is countable, so is $f[A]$ for any function $f$;
- *products*: if $A$ and $B$ are countable, so is $A \times B$;
- *unions*: if $A$ and $B$ are countable, so is $A \cup B$.

**Proof.** Subsets: restrict the labelling. Injections: label $a$ by the label of $f(a)$. Images:
if $a_0, a_1, \ldots$ lists $A$ then $f(a_0), f(a_1), \ldots$ lists $f[A]$. Unions: list $A$ and $B$
alternately, $a_0, b_0, a_1, b_1, \ldots$. Products need $\mathbb{N} \times \mathbb{N}$, below.

**Theorem.** $\mathbb{N} \times \mathbb{N}$ is countable.

**Proof.** The function $(a, b) \mapsto 2^a 3^b$ is an injection into $\mathbb{N}$ by uniqueness of
prime factorisation. Alternatively, walk the grid along its diagonals $a + b = 0, 1, 2, \ldots$:
$(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), \ldots$, which reaches every point after finitely many
steps. Then $A \times B$ injects into $\mathbb{N} \times \mathbb{N}$ by labelling each coordinate.

**Theorem (Cantor).** For every set $X$ there is no surjection $X \to \mathcal{P}(X)$. In
particular $\mathcal{P}(\mathbb{N})$ is uncountable.

**Proof.** Let $f : X \to \mathcal{P}(X)$ and put $D = \{x \in X : x \notin f(x)\}$. If $D = f(a)$
for some $a$, ask whether $a \in D$: by definition of $D$, $a \in D$ exactly when $a \notin f(a) = D$.
That is impossible, so $D$ is not in the image of $f$. If $\mathcal{P}(\mathbb{N})$ were
countable, being nonempty it would have a surjection from $\mathbb{N}$, contradicting this with
$X = \mathbb{N}$.

The set $D$ is built to disagree with $f(x)$ at the point $x$, for every $x$. This is the
*diagonal argument*: imagine a table whose row $x$ records which elements belong to $f(x)$; $D$
flips the diagonal entries, so it differs from every row.

## Worked examples

**Example.** $\mathbb{Z}$ is countable. The list $0, 1, -1, 2, -2, 3, -3, \ldots$ works; as a
formula, $n \mapsto n/2$ for even $n$ and $n \mapsto -(n+1)/2$ for odd $n$ is a bijection
$\mathbb{N} \to \mathbb{Z}$. Even quicker: $(a, b) \mapsto a - b$ is a surjection
$\mathbb{N} \times \mathbb{N} \to \mathbb{Z}$, since $z = z - 0$ for $z \ge 0$ and $z = 0 - (-z)$
for $z < 0$.

**Example.** $\mathbb{Q}$ is countable. The map $(p, q) \mapsto \frac{p}{q}$ from
$\mathbb{Z} \times (\mathbb{N} \setminus \{0\})$ to $\mathbb{Q}$ is a surjection from a countable
set. Many pairs hit the same rational, $\frac{1}{2} = \frac{2}{4}$, but a surjection may repeat.

**Example.** The set of binary sequences $s : \mathbb{N} \to \{0, 1\}$ is uncountable. Given any
list $s_0, s_1, s_2, \ldots$, define $t(n) = 1 - s_n(n)$. Then $t$ differs from $s_n$ at position
$n$, so $t$ is not on the list. Since binary sequences correspond to subsets of $\mathbb{N}$ (a
sequence records which numbers are in), this is Cantor's theorem again; it is also the heart of the
proof that $\mathbb{R}$ is uncountable, using decimal expansions.

## Common mistakes

**Careful.** "Dense" does not mean "uncountable". Between any two rationals lie infinitely many
others, yet $\mathbb{Q}$ is countable. Countability is about listing, not about the order.

**Careful.** To show a set is countable via a listing, every element must appear at some *finite*
position. Listing $\mathbb{N} \times \mathbb{N}$ row by row, $(0,0), (0,1), (0,2), \ldots$, never
reaches $(1, 0)$: that is why one walks along diagonals.

**Careful.** In the diagonal argument, $D$ is a single fixed set. The contradiction comes from
asking one question, "is $a \in D$?", about the one element $a$ with $f(a) = D$.

> In Lean, `Countable α` is defined by the existence of an injection `α → ℕ`.

## Try on paper

1. Give an explicit injection $\mathbb{Z} \times \mathbb{Z} \to \mathbb{N}$.
2. Show that the set of all finite subsets of $\mathbb{N}$ is countable.
3. Prove that if $A$ is uncountable and $B \subseteq A$ is countable, then $A \setminus B$ is
   uncountable.
4. Show that the set of functions $\mathbb{N} \to \mathbb{N}$ is uncountable, by a diagonal
   argument.
5. Prove that the union of countably many sets $A_0, A_1, A_2, \ldots$, each countable, is
   countable. Where do you have to make infinitely many choices?
6. Is the set of irrational numbers countable? Use the uncountability of $\mathbb{R}$.
