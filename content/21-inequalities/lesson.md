## The idea

Algebra is mostly about equations; analysis is mostly about inequalities. To say a sequence
converges, or a function is continuous, is to say certain quantities can be made *small*, and
"small" is measured by distance on the real line. This section (Book, Section 9.1) collects the
basic tools: how to manipulate inequalities, the magnitude $|x|$ and the triangle inequality, and
the inequality of arithmetic and geometric means. One idea recurs throughout: *squares are never
negative*, and many inequalities are that fact in disguise.

## Working with inequalities

The real numbers are an *ordered field*. Besides the usual algebra, for all reals $a, b, c$:

- if $a \le b$ then $a + c \le b + c$;
- if $a \le b$ and $c \ge 0$ then $ac \le bc$, and if $c < 0$ the inequality reverses: $ac \ge bc$;
- $a^2 \ge 0$, with equality only when $a = 0$.

From these, inequalities can be added: if $a \le b$ and $c \le d$ then $a + c \le b + d$. They can
be multiplied only with care: if $0 \le a \le b$ and $0 \le c \le d$ then $ac \le bc \le bd$, where
the first step uses $c \ge 0$ and the second uses $b \ge 0$. Without the sign conditions this fails:
$-3 \le 1$ and $-3 \le 1$, but $9 > 1$.

## Magnitude

**Definition.** The *magnitude* (or *absolute value*) of a real number $x$ is $|x| = x$ if $x \ge 0$
and $|x| = -x$ if $x < 0$. The *distance* between $x$ and $y$ is $|x - y|$.

To prove something about $|x|$, the most direct method is to split into the two cases $x \ge 0$
and $x < 0$. Usually it is better to use the following facts, all of which follow from the
definition by such a case split.

**Theorem.** For all reals $x$, $y$ and $b$:

1. $|x| \ge 0$, and $|x| = 0$ if and only if $x = 0$;
2. $-|x| \le x \le |x|$;
3. $|x| \le b$ if and only if $-b \le x \le b$ (and likewise with $<$);
4. $|xy| = |x|\,|y|$, and in particular $|-x| = |x|$, so $|x - y| = |y - x|$.

Fact 3 is the workhorse: a bound on a magnitude is *two* bounds. For example, $|x - 2| < 1$ means
$-1 < x - 2 < 1$, that is, $1 < x < 3$: the points within distance $1$ of $2$. Fact 4 says distance
is symmetric.

**Theorem (triangle inequality).** For all reals $x, y$, $|x + y| \le |x| + |y|$.

**Proof.** By fact 2, $-|x| \le x \le |x|$ and $-|y| \le y \le |y|$. Adding,
$-(|x| + |y|) \le x + y \le |x| + |y|$, and by fact 3 this says $|x + y| \le |x| + |y|$.

In terms of distance, $|x - z| \le |x - y| + |y - z|$: going via $y$ is never shorter. Equality
in $|x + y| \le |x| + |y|$ holds exactly when $x$ and $y$ do not have strictly opposite signs.

**Theorem (reverse triangle inequality).** For all reals $x, y$, $\left| |x| - |y| \right| \le |x - y|$.

**Proof.** Write $x = (x - y) + y$. The triangle inequality gives $|x| \le |x - y| + |y|$, so
$|x| - |y| \le |x - y|$. Swapping $x$ and $y$, $|y| - |x| \le |y - x| = |x - y|$. By fact 3 these
two bounds together give the claim.

The move "add and subtract the same thing", here $y$, is one of the most common in analysis.

## Means

**Definition.** For non-negative reals $x$ and $y$, the *arithmetic mean* is $\frac{x + y}{2}$ and
the *geometric mean* is $\sqrt{xy}$.

**Theorem (AM–GM).** For $x, y \ge 0$, $\sqrt{xy} \le \frac{x+y}{2}$, with equality if and only if
$x = y$.

**Proof.** Write $u = \sqrt{x}$ and $v = \sqrt{y}$, so $x = u^2$, $y = v^2$ and $\sqrt{xy} = uv$.
Then $0 \le (u - v)^2 = u^2 - 2uv + v^2$, so $2uv \le u^2 + v^2$, which is the claim after dividing
by $2$. Equality holds iff $(u - v)^2 = 0$, iff $u = v$, iff $x = y$ (since $u, v \ge 0$).

The proof is a template. To show $A \le B$, compute $B - A$ and write it as a square, or a sum of
squares, or a square divided by something positive. The general AM–GM inequality says that the
arithmetic mean of $n$ non-negative numbers is at least the $n$th root of their product.

**Example.** For $x > 0$, $x + \frac{1}{x} \ge 2$. Indeed
$$x + \frac{1}{x} - 2 = \frac{x^2 - 2x + 1}{x} = \frac{(x - 1)^2}{x} \ge 0,$$
a square over a positive number. Equality holds only at $x = 1$. This is AM–GM for $x$ and
$\frac{1}{x}$, whose geometric mean is $1$.

**Example (Cauchy–Schwarz in the plane).** For all reals $a, b, c, d$,
$$(ac + bd)^2 \le (a^2 + b^2)(c^2 + d^2).$$
Expanding, the difference of the two sides is $a^2d^2 - 2abcd + b^2c^2 = (ad - bc)^2 \ge 0$. In
three dimensions the difference is $(ay - bx)^2 + (az - cx)^2 + (bz - cy)^2$ for the vectors
$(a, b, c)$ and $(x, y, z)$; such a formula is called *Lagrange's identity*. Geometrically: the
scalar product of two vectors is at most the product of their lengths.

**Example.** If $|x - 3| < 1$ then $|x^2 - 9| < 7$. Indeed $|x^2 - 9| = |x - 3|\,|x + 3|$, and
$2 < x < 4$ gives $5 < x + 3 < 7$, so $|x^2 - 9| < 1 \cdot 7$. Bounding a product by bounding each
factor is exactly how continuity proofs go.

## Common mistakes

**Careful.** Multiplying an inequality by a negative number reverses it, and multiplying by an
expression of unknown sign is not allowed. Dividing both sides by $x$ needs $x > 0$.

**Careful.** There is no rule $|x + y| = |x| + |y|$; the triangle inequality is the best you can
say. For example $|1 + (-1)| = 0 < 2$.

**Careful.** Squaring preserves $\le$ only for non-negative numbers: $-3 \le 2$ but $9 > 4$. Taking
square roots, likewise, needs both sides non-negative.

**Careful.** Do not prove $A \le B$ by starting from $A \le B$ and deriving something true. Start
from something true, such as $(u - v)^2 \ge 0$, and derive $A \le B$; or check every step is
reversible.

## Try on paper

1. Prove that $|x| < \varepsilon$ for every $\varepsilon > 0$ implies $x = 0$.
2. Prove that $|x + y + z| \le |x| + |y| + |z|$, and find when equality holds.
3. Prove that $a^2 + b^2 + c^2 \ge ab + bc + ca$ for all reals $a, b, c$.
4. For $a, b > 0$, prove that $\frac{2ab}{a + b} \le \sqrt{ab}$ (the harmonic mean is at most the geometric mean).
5. Prove AM–GM for four numbers from the two-number case: $(abcd)^{1/4} \le \frac{a+b+c+d}{4}$ for $a, b, c, d \ge 0$.
6. Prove that $|x - 1| < \frac{1}{2}$ implies $\left|\frac{1}{x} - 1\right| < 1$.
