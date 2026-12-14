## The idea

For finite sets, addition, multiplication and powers of natural numbers are really statements about
sets. $2 + 3 = 5$ because putting a 2-element set beside a disjoint 3-element set gives a
5-element set. $2 \cdot 3 = 6$ because there are 6 ordered pairs $(a, b)$ with $a$ from a 2-element
set and $b$ from a 3-element set. $2^3 = 8$ because there are 8 functions from a 3-element set to a
2-element set. These are the addition principle, the multiplication principle and the
function-counting principle from the counting world.

Cardinal arithmetic takes these set constructions as the *definitions* of $+$, $\cdot$ and powers,
so that they make sense for every set, finite or infinite (Book, Section 10.2). The surprise is how
many familiar laws survive, and which ones break.

## Definitions

Recall that $|X| = |Y|$ means there is a bijection $X \to Y$. We write $[n] = \{1, 2, \ldots, n\}$,
so $|[n]| = n$, and $\aleph_0 = |\mathbb{N}|$.

The *disjoint union* $X ⊔ Y$ is a copy of $X$ beside a copy of $Y$, with every element tagged by the
side it came from: formally $X ⊔ Y = (\{0\} \times X) \cup (\{1\} \times Y)$. The tags keep the two
copies apart even when $X$ and $Y$ overlap, so $[2] ⊔ [2]$ has four elements, not two.

**Definition.** For sets $X$ and $Y$,
$$|X| + |Y| = |X ⊔ Y|, \qquad |X| \cdot |Y| = |X \times Y|, \qquad |X|^{|Y|} = |X^Y|,$$
where $X^Y$ is the set of all functions $Y \to X$.

Mind the order in the last one: functions *from* $Y$ *to* $X$ give $|X|^{|Y|}$. Each of the $|Y|$
inputs independently picks one of $|X|$ outputs.

**Careful.** This definition only makes sense if the answer depends on the sizes of $X$ and $Y$, not
on the particular sets. It does: if $f : X \to X'$ and $g : Y \to Y'$ are bijections, then
$(a, b) \mapsto (f(a), g(b))$ is a bijection $X \times Y \to X' \times Y'$, applying $f$ on the
left copy and $g$ on the right is a bijection $X ⊔ Y \to X' ⊔ Y'$, and $h \mapsto f \circ h \circ g^{-1}$
is a bijection $X^Y \to X'^{Y'}$. Mathematicians say the operations are *well defined*.

## The laws, and why they hold

Every law of cardinal arithmetic is proved the same way: write both sides as the size of a set, then
find a bijection between the two sets. There is no induction and no computation, only a matching.

**Theorem.** For all cardinals $\kappa, \lambda, \mu$:

- $\kappa + \lambda = \lambda + \kappa$ and $\kappa \lambda = \lambda \kappa$;
- $\kappa(\lambda + \mu) = \kappa\lambda + \kappa\mu$;
- $\kappa^{\lambda + \mu} = \kappa^\lambda \cdot \kappa^\mu$ and $(\kappa^\lambda)^\mu = \kappa^{\lambda\mu}$.

**Proof.** Take sets $X, Y, Z$ of sizes $\kappa, \lambda, \mu$.
Commutativity of $+$: swap the tags, sending the left copy of $x$ to the right copy of $x$ and vice
versa; this is a bijection $X ⊔ Y \to Y ⊔ X$. Commutativity of $\cdot$: $(x, y) \mapsto (y, x)$.
Distributivity: a pair $(x, w)$ with $w \in Y ⊔ Z$ goes to the left copy of $(x, w)$ if $w$ came
from $Y$, and to the right copy if $w$ came from $Z$. For the first law of exponents, a function
$h : Y ⊔ Z \to X$ is exactly the same information as the pair of its two restrictions, one to $Y$
and one to $Z$; conversely a pair $(f, g)$ glues into one function on $Y ⊔ Z$. The second is
"currying": a function $Z \to X^Y$ is the same as a function of two arguments $Y \times Z \to X$.
In each case the inverse map is evident, so the map is a bijection.

**Theorem.** For every set $X$, $|\mathcal{P}(X)| = 2^{|X|}$.

**Proof.** Send a subset $S \subseteq X$ to its *characteristic function* $\chi_S : X \to \{0, 1\}$,
with $\chi_S(x) = 1$ if $x \in S$ and $0$ otherwise. The inverse sends $f : X \to \{0,1\}$ to
$\{x \in X : f(x) = 1\}$. So $\mathcal{P}(X)$ is in bijection with $\{0, 1\}^X$, whose size is
$2^{|X|}$ by definition.

With Cantor's theorem from the cardinality world this says $\kappa < 2^\kappa$ for every cardinal
$\kappa$: there is no largest cardinal.

## Infinite cardinals absorb

**Theorem.** $n + \aleph_0 = \aleph_0$ for every $n \in \mathbb{N}$, $\aleph_0 + \aleph_0 = \aleph_0$
and $\aleph_0 \cdot \aleph_0 = \aleph_0$.

**Proof.** For $[n] ⊔ \mathbb{N} \to \mathbb{N}$ send $i \in [n]$ to $i - 1$ and $k \in \mathbb{N}$
to $n + k$: this is Hilbert's hotel, everyone moving up $n$ rooms. For $\mathbb{N} ⊔ \mathbb{N} \to \mathbb{N}$
send the left copy of $k$ to $2k$ and the right copy to $2k + 1$; every natural number is
exactly one of even and odd, in exactly one way. For $\mathbb{N} \times \mathbb{N} \to \mathbb{N}$ use
$(m, n) \mapsto 2^m(2n + 1) - 1$: every positive integer is uniquely a power of $2$ times an odd
number.

So the rules of finite arithmetic cannot all hold. In particular there is no cancellation:
$\aleph_0 + 1 = \aleph_0 + 0$, yet $1 \ne 0$. Subtraction and division of infinite cardinals are
therefore not defined.

## Worked examples

**Example.** $|\mathbb{Z}| = \aleph_0$. Split $\mathbb{Z}$ into the nonnegative integers and the
negative ones. Each part is in bijection with $\mathbb{N}$ (via $k \mapsto k$ and $k \mapsto -k-1$),
and the parts are disjoint, so $|\mathbb{Z}| = \aleph_0 + \aleph_0 = \aleph_0$.

**Example.** $|\mathcal{P}(\mathbb{N}) \times \mathcal{P}(\mathbb{N})| = |\mathcal{P}(\mathbb{N})|$.
By the laws above,
$$2^{\aleph_0} \cdot 2^{\aleph_0} = 2^{\aleph_0 + \aleph_0} = 2^{\aleph_0}.$$
The bijection hiding inside: $(S, T) \mapsto \{2s : s \in S\} \cup \{2t + 1 : t \in T\}$ stores $S$
in the even numbers and $T$ in the odd ones. Since $|\mathbb{R}| = 2^{\aleph_0}$, the same
computation shows $|\mathbb{R} \times \mathbb{R}| = |\mathbb{R}|$: the plane has as many points as the line.

**Example.** How many functions $\mathbb{N} \to \{0, 1\}$ are there? $2^{\aleph_0}$, which is the
size of $\mathcal{P}(\mathbb{N})$ and is strictly bigger than $\aleph_0$. Absorption works for sums
and products of $\aleph_0$ with itself, not for powers.

## Common mistakes

- Confusing $X \cup Y$ with $X ⊔ Y$. Only for disjoint $X$ and $Y$ is $|X \cup Y| = |X| + |Y|$; in
  general $|X \cup Y| \le |X| + |Y|$.
- Writing $|X^Y| = |Y|^{|X|}$. The exponent is the size of the domain.
- Concluding $\kappa = 0$ from $\kappa + \kappa = \kappa$. For finite $\kappa$ that is right; for
  infinite $\kappa$ it is false.
- Expecting $2^{\aleph_0} = \aleph_0$ because "$\aleph_0$ absorbs everything". Powers grow strictly.
- Proving a law for finite sets by arithmetic and assuming it holds in general. The proof must be a
  bijection that never uses finiteness.

In Lean, `#α` is the cardinality of a type `α`, and the definitions above are stated as

```
Cardinal.add_def α β : #α + #β = #(α ⊕ β)
```

## Try on paper

1. Show that $\kappa + 0 = \kappa$, $\kappa \cdot 1 = \kappa$, $\kappa^1 = \kappa$ and $\kappa^0 = 1$
   for every cardinal $\kappa$. Which empty set or one-element set is involved in each?
2. Prove $(\kappa^\lambda)^\mu = \kappa^{\lambda\mu}$ by writing down the bijection and its inverse.
3. Find cardinals $\kappa \ne \lambda$ and $\mu$ with $\kappa \cdot \mu = \lambda \cdot \mu$ and
   $\mu \ne 0$.
4. Show that $|\mathbb{Q}| = \aleph_0$ using only $\aleph_0 \cdot \aleph_0 = \aleph_0$, the
   absorption laws, and the Cantor–Schröder–Bernstein theorem.
5. Show that $\aleph_0^{\aleph_0} = 2^{\aleph_0}$. (Hint: $2 \le \aleph_0 \le 2^{\aleph_0}$, and use
   the laws of exponents.)
6. Prove that $|\mathbb{R}^n| = |\mathbb{R}|$ for every $n \ge 1$.
