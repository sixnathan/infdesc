## The idea

The numbers $1, \frac12, \frac13, \frac14, \dots$ "approach $0$", but no term ever equals $0$, so
"approach" needs a precise meaning before we can prove anything about it. The definition that
mathematicians settled on, in the nineteenth century after a long struggle, replaces the vague
picture with a game between two players. A sceptic names a tolerance $\varepsilon > 0$, as small as
they like. You must answer with a point $N$ in the sequence beyond which *every* term lies within
$\varepsilon$ of the claimed limit. If you can always answer, the sequence converges.

This is the first place in the course where three quantifiers are stacked
($\forall\,\exists\,\forall$), and most of the difficulty of analysis comes from handling them in the
right order (Book, §9.2).

## Definitions

A *sequence* of real numbers is a function $a : \mathbb{N} \to \mathbb{R}$; we write $a_n$ for $a(n)$
and $(a_n)$ for the whole sequence.

**Definition.** A sequence $(a_n)$ *converges to* $L \in \mathbb{R}$ if
$$\forall \varepsilon > 0,\ \exists N \in \mathbb{N},\ \forall n \ge N,\ |a_n - L| < \varepsilon.$$
We then write $a_n \to L$ and call $L$ a *limit* of the sequence. A sequence that converges to no
real number *diverges*.

Read the definition from the outside in. The $\varepsilon$ comes first, so $N$ may depend on
$\varepsilon$: smaller tolerances usually force later starting points. The final $\forall n \ge N$
says the terms must stay close *from then on*, not just touch the target once. Since
$|a_n - L| < \varepsilon$ means $L - \varepsilon < a_n < L + \varepsilon$, the condition says that
the *tail* of the sequence lies in an open interval around $L$.

The negation, which you need to prove divergence, is obtained by pushing $\neg$ through each
quantifier: $(a_n)$ does *not* converge to $L$ if
$$\exists \varepsilon > 0,\ \forall N \in \mathbb{N},\ \exists n \ge N,\ |a_n - L| \ge \varepsilon.$$
So there is one fixed tolerance that infinitely many terms violate.

## Key results

**Theorem (Archimedean property).** For every real $x$ there is a natural number $N > x$.

This is a basic property of $\mathbb{R}$, a consequence of its completeness. It is the tool that
produces $N$ in nearly every concrete limit: to make $\frac1n < \varepsilon$, choose $N > \frac1\varepsilon$.

**Theorem (uniqueness of limits).** If $a_n \to L$ and $a_n \to M$, then $L = M$.

**Proof.** Suppose $L \ne M$ and let $\varepsilon = \frac{|L - M|}{2} > 0$. There are $N_1$ and $N_2$
with $|a_n - L| < \varepsilon$ for $n \ge N_1$ and $|a_n - M| < \varepsilon$ for $n \ge N_2$. Take
$n = \max(N_1, N_2)$; both apply, and by the triangle inequality
$$|L - M| \le |L - a_n| + |a_n - M| < 2\varepsilon = |L - M|,$$
which is absurd. The point is that two intervals of radius half the gap cannot overlap, and the
tail cannot sit in both.

Uniqueness is what entitles us to write $\lim_{n \to \infty} a_n = L$.

**Theorem (limit laws).** If $a_n \to L$ and $b_n \to M$, and $c \in \mathbb{R}$, then
$a_n + b_n \to L + M$ and $c\,a_n \to cL$.

**Proof.** For the sum, the error splits as
$(a_n + b_n) - (L + M) = (a_n - L) + (b_n - M)$, so it is enough to make each piece smaller than
$\frac\varepsilon2$; this is the "$\frac\varepsilon2$ trick". Choose $N_1$, $N_2$ for tolerance
$\frac\varepsilon2$ and take $N = \max(N_1, N_2)$. For the multiple,
$|c\,a_n - cL| = |c|\,|a_n - L|$, so ask for $|a_n - L| < \frac{\varepsilon}{|c| + 1}$; then
$|c|\,|a_n - L| < \frac{|c|}{|c|+1}\varepsilon < \varepsilon$. Dividing by $|c| + 1$ rather than $|c|$
avoids a separate case for $c = 0$.

**Theorem (squeeze theorem).** If $a_n \le b_n \le c_n$ for all $n$, and $a_n \to L$ and $c_n \to L$,
then $b_n \to L$.

**Proof.** Given $\varepsilon > 0$, beyond some $N$ we have both $L - \varepsilon < a_n$ and
$c_n < L + \varepsilon$. Then $L - \varepsilon < a_n \le b_n \le c_n < L + \varepsilon$. No halving is
needed, because each bound is used on one side only.

A recurring move in all of these: a fact true from $N_1$ on and another true from $N_2$ on are both
true from $\max(N_1, N_2)$ on. "Eventually" statements can always be combined, finitely many at a time.

## Worked examples

**Example.** $\frac{1}{n+1} \to 0$. *Scratch work* (not part of the proof): we want
$\frac1{n+1} < \varepsilon$, i.e. $n + 1 > \frac1\varepsilon$, which holds once $n > \frac1\varepsilon$.
*Proof*: let $\varepsilon > 0$; by the Archimedean property choose $N > \frac1\varepsilon$. For
$n \ge N$, $n\varepsilon \ge N\varepsilon > 1$, so $(n+1)\varepsilon > 1$, i.e.
$\left|\frac{1}{n+1} - 0\right| < \varepsilon$. Notice the proof is written forwards but was found
backwards, starting from the inequality we wanted.

**Example.** $\frac{n+2}{n+1} \to 1$. The algebra $\frac{n+2}{n+1} - 1 = \frac{1}{n+1}$ reduces this to
the previous example, with the same $N$. Most limits of rational functions are handled by
simplifying the error and bounding it by a multiple of $\frac1n$.

**Example.** $(-1)^n$ diverges. Suppose it converged to $L$. Take $\varepsilon = 1$ and the
corresponding $N$. The terms $a_N$ and $a_{N+1}$ are $1$ and $-1$ in some order, and both lie within
$1$ of $L$, so $2 = |1 - (-1)| \le |1 - L| + |L - (-1)| < 2$, a contradiction. The tolerance is half
the distance between two values the sequence keeps returning to.

> Changing finitely many terms never affects convergence or the limit: just take $N$ beyond them.

## Common mistakes

**Careful.** $N$ may depend on $\varepsilon$, but not on $n$. "Take $N = n$" is meaningless, since
$n$ is introduced *after* $N$.

**Careful.** Showing that *some* term is close to $L$ is not enough; every term from $N$ on must be.
The sequence $0, 1, 0, 1, \dots$ has terms equal to $0$ arbitrarily far out, but does not converge.

**Careful.** The scratch work that finds $N$ usually runs backwards from the goal. On paper the proof
must run forwards: state $N$, then verify the inequality for an arbitrary $n \ge N$.

**Careful.** In the sum law, using tolerance $\varepsilon$ for each sequence only gives an error below
$2\varepsilon$. That is in fact harmless (since $\varepsilon$ was arbitrary), but you must then say so;
choosing $\frac\varepsilon2$ up front is cleaner.

## Try on paper

1. Prove that $\frac{3n + 1}{n + 2} \to 3$, giving an explicit $N$ in terms of $\varepsilon$.
2. Prove that if $a_n \to L$ then $|a_n| \to |L|$. (Use the reverse triangle inequality: $||x| - |y|| \le |x - y|$.)
3. Prove that if $a_n \to L$ and $b_n \to M$ then $a_n - b_n \to L - M$.
4. Show that a convergent sequence is *bounded*: there is $B$ with $|a_n| \le B$ for all $n$.
5. Prove that $a_n \to 0$ if and only if $|a_n| \to 0$.
6. (Harder.) Prove that if $a_n \to L$ and $b_n \to M$ then $a_n b_n \to LM$. Hint: write
   $a_n b_n - LM = a_n(b_n - M) + M(a_n - L)$ and use exercise 4.
