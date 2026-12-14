## The idea

A function $f \colon X \to Y$ can fail to match up $X$ and $Y$ perfectly in two separate ways. It can *collide*, sending two different inputs to one output, and it can *miss*, leaving some element of $Y$ that is nobody's output. Functions that never collide are *injective*; functions that never miss are *surjective*; functions that do neither are *bijections*, and those are exactly the functions that can be undone. This is Book, Section 3.2, and it is the foundation for comparing the sizes of sets later on.

## Definitions

**Definition.** A function $f \colon X \to Y$ is *injective* (an *injection*, or *one-to-one*) if for all $a, b \in X$,
$$f(a) = f(b) \Rightarrow a = b.$$

This is the contrapositive of "different inputs give different outputs", and it is the useful form: it turns an equation between outputs into an equation between inputs.

**Definition.** $f$ is *surjective* (a *surjection*, or *onto*) if for every $y \in Y$ there is some $x \in X$ with $f(x) = y$. Equivalently, $f[X] = Y$.

**Definition.** $f$ is *bijective* (a *bijection*) if it is both injective and surjective.

The logical shapes of these definitions tell you how to prove them, and how to refute them:

- To prove $f$ injective: let $a, b \in X$, assume $f(a) = f(b)$, and deduce $a = b$.
- To prove $f$ not injective: exhibit $a \ne b$ with $f(a) = f(b)$.
- To prove $f$ surjective: let $y \in Y$, find an $x \in X$ (usually by solving $f(x) = y$ on scrap paper), and check $f(x) = y$.
- To prove $f$ not surjective: exhibit one $y \in Y$ and show that $f(x) \ne y$ for every $x \in X$.

**Example.** Let $f \colon \mathbb{Z} \to \mathbb{Z}$, $f(x) = 2x + 3$. It is injective: from $2a + 3 = 2b + 3$ we get $a = b$. It is not surjective: $f(x)$ is always odd, so $0$ is never an output. Now consider the same formula as a function $\mathbb{Q} \to \mathbb{Q}$. Given $y$, the input $x = (y - 3)/2$ is rational and $f(x) = y$, so this function is a bijection. Injectivity and surjectivity are properties of the function together with its domain and codomain, not of the formula.

**Example.** Squaring $\mathbb{Z} \to \mathbb{Z}$ is neither: $1$ and $-1$ collide, and $2$ is missed. Squaring $\mathbb{N} \to \mathbb{N}$ is injective but not surjective.

**Careful.** In a surjectivity proof the input must lie in the domain. For $n \mapsto 2n$ on $\mathbb{Z}$, "take $x = y/2$" fails when $y$ is odd; in fact $1$ is not an output.

## Composites

**Theorem.** Let $f \colon X \to Y$ and $g \colon Y \to Z$.

1. If $f$ and $g$ are injective, so is $g \circ f$.
2. If $f$ and $g$ are surjective, so is $g \circ f$.
3. If $g \circ f$ is injective, then $f$ is injective.
4. If $g \circ f$ is surjective, then $g$ is surjective.

**Proof.** (1) If $g(f(a)) = g(f(b))$, injectivity of $g$ gives $f(a) = f(b)$ and then injectivity of $f$ gives $a = b$. (2) Given $z \in Z$, pick $y$ with $g(y) = z$, then $x$ with $f(x) = y$; then $(g \circ f)(x) = z$. Notice the order: you work backwards from $z$. (3) If $f(a) = f(b)$, apply $g$ to get $(g \circ f)(a) = (g \circ f)(b)$, so $a = b$. (4) If $z = g(f(x))$, then $z$ is the output of $g$ at $f(x)$.

In (3) and (4), nothing is claimed about the other function, and nothing can be.

**Example.** Let $f \colon \mathbb{N} \to \mathbb{Z}$ be the inclusion $f(n) = n$ and $g \colon \mathbb{Z} \to \mathbb{N}$ be $g(x) = |x|$. Then $g \circ f = \mathrm{id}_{\mathbb{N}}$ is a bijection, yet $f$ is not surjective and $g$ is not injective.

## Inverses

**Definition.** Let $f \colon X \to Y$ and $g \colon Y \to X$. Then $g$ is a *left inverse* of $f$ if $g \circ f = \mathrm{id}_X$, that is $g(f(x)) = x$ for all $x \in X$, and a *right inverse* of $f$ if $f \circ g = \mathrm{id}_Y$, that is $f(g(y)) = y$ for all $y \in Y$. If $g$ is both, it is an *inverse* of $f$.

**Theorem.** A function with a left inverse is injective; a function with a right inverse is surjective.

**Proof.** If $g \circ f = \mathrm{id}_X$ and $f(a) = f(b)$, then $a = g(f(a)) = g(f(b)) = b$. If $f \circ g = \mathrm{id}_Y$, then each $y \in Y$ is the output of $f$ at $g(y)$.

(Alternatively, these are cases (3) and (4) of the previous theorem, since identity functions are bijections.)

The converses are where things get interesting. Suppose $f$ is surjective. For each $y$ there is at least one $x$ with $f(x) = y$; to build a right inverse we must pick one such $x$ for every $y$ at once, and in general there is no rule telling us which. The *axiom of choice* says that such simultaneous choices can always be made. With it, every surjection has a right inverse. Similarly, every injection with nonempty domain has a left inverse: send each output back to its unique input, and send everything outside $f[X]$ to some fixed element of $X$.

**Careful.** An injection $\varnothing \to Y$ with $Y$ nonempty has no left inverse, since there is no function from a nonempty set to $\varnothing$.

**Theorem.** $f$ is a bijection if and only if it has an inverse. In that case the inverse is unique, and is written $f^{-1}$.

**Proof.** If $f$ has an inverse, the previous theorem makes it injective and surjective. Conversely, if $f$ is bijective, take a right inverse $g$. For $x \in X$ we have $f(g(f(x))) = f(x)$, so injectivity gives $g(f(x)) = x$, and $g$ is a left inverse too. (Here no real choice is involved, since each $y$ has exactly one preimage.) For uniqueness, if $g$ and $h$ are both inverses, then
$$g = g \circ \mathrm{id}_Y = g \circ (f \circ h) = (g \circ f) \circ h = \mathrm{id}_X \circ h = h.$$

The same calculation shows that if $f$ has a left inverse $g$ and a right inverse $h$, then $g = h$. One-sided inverses on their own need not be unique: the inclusion $\mathbb{N} \to \mathbb{Z}$ has left inverses $x \mapsto |x|$ and $x \mapsto \max(x, 0)$.

**Example.** $f(x) = 3 - x$ on $\mathbb{Z}$ is its own inverse, since $3 - (3 - x) = x$. So it is a bijection, with no separate injectivity or surjectivity argument needed.

## Images and preimages again

The strict containments from the last world are explained by these properties. For any $f$, $A \subseteq f^{-1}[f[A]]$, with equality for every $A$ when $f$ is injective: if $f(x) = f(a)$ with $a \in A$, injectivity gives $x = a \in A$. Dually $f[f^{-1}[B]] \subseteq B$, with equality for every $B$ when $f$ is surjective.

## Common mistakes

- Proving injectivity by checking a few pairs of inputs. You need *all* pairs, so start from arbitrary $a, b$ with $f(a) = f(b)$.
- Writing the definition of injectivity backwards: $a = b \Rightarrow f(a) = f(b)$ holds for every function.
- Writing $f^{-1}$ for the inverse of a function before checking it is a bijection. (The preimage $f^{-1}[B]$ always exists; the function $f^{-1}$ does not.)
- Concluding from "$g \circ f$ is bijective" that $f$ and $g$ are.

## Try on paper

1. Decide which are injective and which surjective: $n \mapsto n + 5$ on $\mathbb{Z}$; $n \mapsto n + 5$ on $\mathbb{N}$; $x \mapsto x^3$ on $\mathbb{R}$; $n \mapsto \lfloor n/2 \rfloor$ on $\mathbb{Z}$.
2. Prove that if $f$ is surjective then $f[f^{-1}[B]] = B$ for every $B \subseteq Y$.
3. Prove that if $g \circ f$ is a bijection then $f$ is injective and $g$ is surjective. Give an example where neither is a bijection.
4. Prove that $f$ is injective if and only if $f[A \cap B] = f[A] \cap f[B]$ for all $A, B \subseteq X$.
5. Let $X$ be nonempty. Prove that $f \colon X \to Y$ is injective if and only if it has a left inverse.
6. Prove that if $f \colon X \to Y$ and $g \colon Y \to Z$ are bijections, then $g \circ f$ is a bijection and $(g \circ f)^{-1} = f^{-1} \circ g^{-1}$.
