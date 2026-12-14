## The idea

What could $1 + \frac12 + \frac14 + \frac18 + \cdots$ mean? Nobody can perform infinitely many
additions, so an infinite sum has to be *defined*, and the definition reduces it to something we
already understand: the limit of a sequence. We add up finitely many terms, watch what happens as
we take more and more of them, and call the limit (if there is one) the sum. Everything in this
world is either an exact computation with finite sums or an argument about their limit
(Book, §9.3).

## Definitions

**Definition.** Let $(a_k)$ be a sequence of real numbers. Its $n$-th *partial sum* is
$$s_n = \sum_{k=0}^{n-1} a_k = a_0 + a_1 + \cdots + a_{n-1},$$
the sum of the first $n$ terms. The *series* $\sum a_k$ *converges* to $L$ if $s_n \to L$; we then
write $\sum_{k=0}^{\infty} a_k = L$ and call $L$ the *sum* of the series. Otherwise the series
*diverges*.

> Some books let $s_n$ include $a_n$. Shifting the index by one changes nothing about convergence.

Two facts make partial sums easy to reason about. The *empty sum* $s_0$ has no terms and equals $0$,
the identity for addition, just as an empty product is $1$. And each partial sum is the previous one
plus one term: $s_{n+1} = s_n + a_n$. Together these are a recursive definition of $(s_n)$, which is
why finite sums and induction go so well together.

A sequence $(s_n)$ is *increasing* if $s_n \le s_{n+1}$ for all $n$ (equivalently, $s_m \le s_n$
whenever $m \le n$), and *bounded above* if some $B$ satisfies $s_n \le B$ for all $n$.

## Key results

**Theorem (finite sums).** For all $n$, if $a_k \le b_k$ for every $k$ then
$\sum_{k<n} a_k \le \sum_{k<n} b_k$; and $\sum_{k<n} c\,a_k = c \sum_{k<n} a_k$.

Both follow by induction on $n$ from the recursive description above; the second is the
distributive law applied $n$ times.

**Theorem (telescoping).** For any $f : \mathbb{N} \to \mathbb{R}$,
$$\sum_{k=0}^{n-1} (f(k+1) - f(k)) = f(n) - f(0).$$

**Proof.** Written out, the sum is $(f(1) - f(0)) + (f(2) - f(1)) + \cdots + (f(n) - f(n-1))$;
each $f(j)$ with $0 < j < n$ appears once with each sign and cancels. Formally, induction on $n$.

**Theorem (geometric sum).** If $x \ne 1$, then $\sum_{k=0}^{n-1} x^k = \frac{x^n - 1}{x - 1}$.

**Proof.** Each term of $(x - 1)\sum_{k<n} x^k$ is $x^{k+1} - x^k$, so the sum telescopes to
$x^n - 1$. Divide by $x - 1 \ne 0$.

**Theorem (monotone convergence).** An increasing sequence of reals that is bounded above converges.

This is where the *completeness* of $\mathbb{R}$ enters: the limit is the least upper bound of the
terms, and the least upper bound exists because $\mathbb{R}$ has no gaps. Over $\mathbb{Q}$ it fails:
the decimal truncations $1, 1.4, 1.41, 1.414, \dots$ of $\sqrt2$ increase and are bounded by $2$, but
have no rational limit.

**Theorem.** If $(s_n)$ is increasing and $s_n \to L$, then $s_n \le L$ for every $n$.

**Proof.** Suppose $s_n > L$ for some $n$, and take $\varepsilon = s_n - L > 0$. From some $N$ on,
every term is less than $L + \varepsilon = s_n$. But a term with index $m \ge \max(N, n)$ satisfies
$s_m \ge s_n$, since the sequence is increasing. Contradiction.

**Theorem (comparison test).** If $0 \le a_k \le b_k$ for all $k$ and $\sum b_k$ converges, then
$\sum a_k$ converges.

**Proof.** Let $s_n$ and $t_n$ be the partial sums of $\sum a_k$ and $\sum b_k$, and $M$ the sum of
$\sum b_k$. Since $a_k \ge 0$, $(s_n)$ is increasing. Since $b_k \ge a_k \ge 0$, $(t_n)$ is increasing
too, so $t_n \le M$ by the previous theorem. Hence $s_n \le t_n \le M$, and $(s_n)$ is increasing and
bounded above, so it converges by monotone convergence.

Notice that the proof never names the sum of $\sum a_k$; completeness supplies it. This is typical:
for most convergent series the existence of the sum is easy and its value is hard (or unknown).

## Worked examples

**Example (geometric series).** For $x = \frac12$, the geometric sum gives
$s_n = \frac{(1/2)^n - 1}{1/2 - 1} = 2 - 2\left(\frac12\right)^n$. So $|s_n - 2| = 2\left(\frac12\right)^n$,
and given $\varepsilon > 0$ we choose $N$ with $\left(\frac12\right)^N < \frac\varepsilon2$ (possible
since powers of a number in $[0, 1)$ tend to $0$). For $n \ge N$, $\left(\frac12\right)^n \le \left(\frac12\right)^N$,
so $|s_n - 2| < \varepsilon$. Thus $\sum_{k=0}^{\infty} \frac{1}{2^k} = 2$. In general,
$\sum_{k=0}^{\infty} x^k = \frac{1}{1-x}$ when $|x| < 1$.

**Example (telescoping series).** Since $\frac{1}{(k+1)(k+2)} = \frac{1}{k+1} - \frac{1}{k+2}$
(partial fractions),
$$\sum_{k=0}^{n-1} \frac{1}{(k+1)(k+2)} = 1 - \frac{1}{n+1} \to 1.$$
So $\frac{1}{1\cdot2} + \frac{1}{2\cdot3} + \frac{1}{3\cdot4} + \cdots = 1$.

**Example (comparison).** For $k \ge 1$, $\frac{1}{(k+1)^2} \le \frac{1}{k(k+1)}$, and the latter
series converges by the previous example (shifted by one). By comparison
$\sum \frac{1}{(k+1)^2}$ converges, and its sum is at most $1 + 1 = 2$. (Its actual value,
$\frac{\pi^2}{6}$, took Euler to find.)

## Common mistakes

**Careful.** If $\sum a_k$ converges then $a_k \to 0$, but not conversely. The *harmonic series*
$\sum \frac{1}{k+1}$ has terms tending to $0$ and still diverges: the terms from $\frac{1}{2^j + 1}$ to
$\frac{1}{2^{j+1}}$ number $2^j$ and each is at least $\frac{1}{2^{j+1}}$, so they add up to at least
$\frac12$, infinitely often.

**Careful.** The comparison test needs $a_k \ge 0$. Without it, $a_k = -1 \le 0 = b_k$ gives a
divergent $\sum a_k$ next to a convergent $\sum b_k$.

**Careful.** The geometric sum formula needs $x \ne 1$ (for $x = 1$ the sum is $n$), and the infinite
geometric series needs $|x| < 1$. Algebra that "proves" $1 + 2 + 4 + \cdots = -1$ ignores this.

**Careful.** Don't manipulate an infinite sum like a finite one before you know it converges.
Rearranging or regrouping $1 - 1 + 1 - 1 + \cdots$ can "show" that it equals $0$ or $1$; in fact it
diverges.

## Try on paper

1. Compute $\sum_{k=0}^{n-1} (2k + 1)$ by telescoping. (Find $f$ with $f(k+1) - f(k) = 2k + 1$.)
2. Find the sum of $\sum_{k=0}^{\infty} \frac{2}{3^k}$, proving convergence with the geometric sum formula.
3. Prove that if $\sum a_k$ converges then $a_k \to 0$. (Hint: $a_n = s_{n+1} - s_n$.)
4. Show that $\sum_{k=0}^{\infty} \frac{1}{(k+1)(k+3)}$ converges and find its sum.
5. Use the comparison test to show that $\sum \frac{1}{k!}$ converges. (Compare with $\frac{1}{2^{k-1}}$ for $k \ge 1$.)
6. (Harder.) Prove that the harmonic series diverges, by showing $s_{2^j} \ge 1 + \frac j2$.
