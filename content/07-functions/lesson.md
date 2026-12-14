## The idea

Almost every object in mathematics is either a set or a function between sets. A function is a rule that takes an input from one set and returns exactly one output in another. This chapter section (Book, Section 3.1) makes that precise, and then studies the two ways a function moves whole sets around: forwards, as *images*, and backwards, as *preimages*. These two operations come back constantly, in counting, in topology, in algebra, so it pays to know their rules cold.

## Functions and when they are equal

**Definition.** A *function* $f \colon X \to Y$ consists of a set $X$, its *domain*, a set $Y$, its *codomain*, and an assignment of exactly one element $f(x) \in Y$ to each $x \in X$.

The phrase "exactly one" carries two demands: every input has an output, and no input has two. A "rule" like $x \mapsto \sqrt{x}$ is not a function $\mathbb{R} \to \mathbb{R}$, because negative inputs have no output; and "$y$ with $y^2 = x$" is not a function $[0, \infty) \to \mathbb{R}$, because $x = 4$ would have two.

When are two functions the same? Not when their formulas look the same, but when they *do* the same thing.

**Definition.** Functions $f, g \colon X \to Y$ are *equal* when $f(x) = g(x)$ for every $x \in X$. This is the principle of *function extensionality*.

So to prove $f = g$ you fix an arbitrary $x$ and prove $f(x) = g(x)$, the same move as proving two sets equal by taking an arbitrary element.

**Example.** The functions $x \mapsto (x + 1)^2$ and $x \mapsto x^2 + 2x + 1$ on $\mathbb{Z}$ are equal: two different formulas, one function.

**Careful.** The domain and codomain are part of the function. Squaring as a map $\mathbb{R} \to \mathbb{R}$ and squaring as a map $\mathbb{R} \to [0, \infty)$ have the same values but are different functions, and this matters: the second hits every element of its codomain and the first does not.

## Composition and identity

**Definition.** Given $f \colon X \to Y$ and $g \colon Y \to Z$, the *composite* $g \circ f \colon X \to Z$ is defined by $(g \circ f)(x) = g(f(x))$.

Read $g \circ f$ right to left: first $f$, then $g$. Order matters. With $f(x) = x + 1$ and $g(x) = 2x$ on $\mathbb{Z}$, we get $(g \circ f)(x) = 2x + 2$ but $(f \circ g)(x) = 2x + 1$.

**Theorem.** Composition is associative: $(h \circ g) \circ f = h \circ (g \circ f)$ whenever the composites make sense.

**Proof.** Both sides send $x$ to $h(g(f(x)))$, by unfolding the definition twice. By function extensionality they are equal.

Because of this we can write $h \circ g \circ f$ without brackets.

**Definition.** The *identity function* $\mathrm{id}_X \colon X \to X$ is given by $\mathrm{id}_X(x) = x$.

**Theorem.** For $f \colon X \to Y$, we have $f \circ \mathrm{id}_X = f$ and $\mathrm{id}_Y \circ f = f$.

The identity plays the role for composition that $0$ plays for addition and $1$ for multiplication. The next world asks when a function can be "undone", that is, composed with something to give an identity.

## Characteristic functions

**Definition.** For $A \subseteq X$, the *characteristic function* $\chi_A \colon X \to \{0, 1\}$ sends $x$ to $1$ if $x \in A$ and to $0$ if $x \notin A$.

A subset and its characteristic function carry the same information: $A = \{ x \in X \mid \chi_A(x) = 1 \}$, and $A = B$ exactly when $\chi_A = \chi_B$. So statements about sets become statements about $0$s and $1$s, which can be computed. For example:
$$\chi_{A \cap B} = \chi_A \cdot \chi_B, \qquad \chi_{X \setminus A} = 1 - \chi_A, \qquad \chi_{A \cup B} = \chi_A + \chi_B - \chi_A \cdot \chi_B.$$
Each is proved by cases: decide whether $x \in A$ and whether $x \in B$, and check each of the four combinations. If $X$ is finite, adding up $\chi_A(x)$ over all $x \in X$ counts the elements of $A$, which is how the third identity becomes the inclusion–exclusion formula $|A \cup B| = |A| + |B| - |A \cap B|$.

## Images and preimages

**Definition.** Let $f \colon X \to Y$. The *image* of $A \subseteq X$ is
$$f[A] = \{ f(x) \mid x \in A \},$$
so $y \in f[A]$ means: there is some $x \in A$ with $f(x) = y$. The *preimage* of $B \subseteq Y$ is
$$f^{-1}[B] = \{ x \in X \mid f(x) \in B \}.$$

The two definitions have different shapes, and that shapes the proofs. Membership of a preimage is a plain statement: $x \in f^{-1}[B]$ just *means* $f(x) \in B$. Membership of an image is an existential statement. To prove $y \in f[A]$ you must produce a witness $x \in A$ with $f(x) = y$; to use $y \in f[A]$, you say "write $y = f(x)$ with $x \in A$" and continue with that $x$.

**Careful.** The notation $f^{-1}[B]$ makes sense for every function. It does not mean $f$ has an inverse.

**Example.** Let $f \colon \mathbb{Z} \to \mathbb{Z}$, $f(x) = x^2$. Then $f[\{-1, 0, 1, 2\}] = \{0, 1, 4\}$, and $f^{-1}[\{1, 2, 3, 4\}] = \{-2, -1, 1, 2\}$, since no integer squares to $2$ or $3$.

**Example.** For $f(n) = n + 1$ on $\mathbb{Z}$, the image of $\{ n \mid n \ge 0 \}$ is $\{ n \mid n \ge 1 \}$. Computing an image always takes two containments: every output lands in the proposed set (take $m \ge 0$; then $m + 1 \ge 1$), and every element of the proposed set is an output (given $n \ge 1$, the input $n - 1 \ge 0$ works).

## The rules

**Theorem.** Let $f \colon X \to Y$, let $A, A' \subseteq X$ and $B, B' \subseteq Y$.

1. If $A \subseteq A'$ then $f[A] \subseteq f[A']$.
2. $f[A \cup A'] = f[A] \cup f[A']$, but only $f[A \cap A'] \subseteq f[A] \cap f[A']$.
3. $f^{-1}[B \cap B'] = f^{-1}[B] \cap f^{-1}[B']$, $f^{-1}[B \cup B'] = f^{-1}[B] \cup f^{-1}[B']$, and $f^{-1}[Y \setminus B] = X \setminus f^{-1}[B]$.
4. $f[f^{-1}[B]] \subseteq B$ and $A \subseteq f^{-1}[f[A]]$.
5. For $g \colon Y \to Z$, $(g \circ f)[A] = g[f[A]]$.

**Proof of 2, the union.** If $y \in f[A \cup A']$, write $y = f(x)$ with $x \in A \cup A'$; if $x \in A$ then $y \in f[A]$, otherwise $y \in f[A']$. Conversely, an element $f(x)$ with $x \in A$ is in $f[A \cup A']$ because $A \subseteq A \cup A'$, and likewise for $A'$.

**Proof of 3.** Preimages commute with everything because membership just unfolds: $x \in f^{-1}[B \cap B']$ iff $f(x) \in B \cap B'$ iff $f(x) \in B$ and $f(x) \in B'$. The other two are the same with "or" and "not".

Why the asymmetry between images and preimages? An image is about *some* input, and "some input lies in $A$ and some input lies in $A'$" does not give one input lying in both.

**Example.** Let $f \colon \mathbb{Z} \to \mathbb{Z}$ be the constant function $0$, $A = \{1\}$ and $A' = \{2\}$. Then $f[A \cap A'] = f[\varnothing] = \varnothing$, while $f[A] \cap f[A'] = \{0\}$.

The containments in 4 can also be strict. With $f(x) = x^2$ on $\mathbb{Z}$: $f[f^{-1}[\{-1, 4\}]] = f[\{-2, 2\}] = \{4\}$, because $-1$ is not an output; and $f^{-1}[f[\{2\}]] = f^{-1}[\{4\}] = \{-2, 2\}$, because $-2$ shares its output with $2$. Those two failures are exactly what surjectivity and injectivity rule out, the subject of the next world.

## Common mistakes

- Proving $y \in f[A]$ by computing $f(y)$. You need an *input* that maps to $y$, not the output of $y$.
- Forgetting to name the witness. "$y \in f[A]$, so $y = f(x)$ for some $x \in A$" is the sentence every image proof starts with.
- Writing $g \circ f$ but applying $g$ first.
- Treating functions with the same formula but different codomains as equal.

## Try on paper

1. Let $f \colon \mathbb{Z} \to \mathbb{Z}$, $f(x) = 3x - 1$. Find $f[\{0, 1, 2\}]$ and $f^{-1}[\{-1, 0, 1, 2\}]$.
2. Prove $f^{-1}[B \cup C] = f^{-1}[B] \cup f^{-1}[C]$ and $f^{-1}[Y \setminus B] = X \setminus f^{-1}[B]$.
3. Prove $f[A \cap B] \subseteq f[A] \cap f[B]$, and find a non-constant $f \colon \mathbb{Z} \to \mathbb{Z}$ for which the containment is strict.
4. Prove $\chi_{A \cup B} = \chi_A + \chi_B - \chi_A \cdot \chi_B$ as functions $X \to \mathbb{Z}$.
5. For $f \colon X \to Y$ and $g \colon Y \to Z$, prove $(g \circ f)^{-1}[C] = f^{-1}[g^{-1}[C]]$.
6. Prove $f[A] \setminus f[B] \subseteq f[A \setminus B]$. Does the reverse containment always hold?
