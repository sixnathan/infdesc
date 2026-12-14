## The idea

Many statements are claims about *every* natural number: $1 + 3 + \dots + (2n-1) = n^2$, or
$3 \mid n^3 + 2n$, or $n < 2^n$. Checking $n = 0, 1, 2, \dots, 1000$ proves nothing about
$n = 1001$. What we need is a way to reach every natural number in finitely many reasoning
steps, and the structure of $\mathbb{N}$ gives exactly that: every natural number is reached from
$0$ by adding $1$ some number of times. If a property holds at $0$, and passes from each number to
the next, it must hold everywhere. This is *proof by induction* (Book, Section 4.2), the main
tool for statements about all natural numbers.

## The principle

**Theorem (weak induction).** Let $p(n)$ be a statement about natural numbers $n$. Suppose

- (base case) $p(0)$ is true, and
- (induction step) for every $k \in \mathbb{N}$, if $p(k)$ is true then $p(k+1)$ is true.

Then $p(n)$ is true for every $n \in \mathbb{N}$.

In the induction step, the assumption $p(k)$ is called the *induction hypothesis*. Note what the
step asks: not that $p(k)$ is true (that is what we are trying to prove), but that $p(k)$ *implies*
$p(k+1)$. You assume $p(k)$, and from it you derive $p(k+1)$.

**Why it works.** In the Peano world, $\mathbb{N}$ was built from $0$ and the successor
operation, and induction is part of what that means: the set of $n$ for which $p(n)$ holds
contains $0$ and is closed under $n \mapsto n + 1$, so it is all of $\mathbb{N}$. Informally:
$p(0)$ gives $p(1)$, which gives $p(2)$, and so on, a chain of dominoes in which every domino is
eventually knocked over.

**Starting later.** Some statements are only true from some point on, like $2n + 1 < 2^n$,
which fails for $n \le 2$. The same principle works from any base $b$: if $p(b)$ holds and
$p(k) \to p(k+1)$ for every $k \ge b$, then $p(n)$ holds for every $n \ge b$. In the step you may
use the extra hypothesis $k \ge b$, and you often need to.

## Writing an induction proof

A proof by induction has a fixed shape, and a reader should be able to see it.

1. Say what you are inducting on and state $p(n)$ precisely.
2. Prove the base case.
3. Fix $k$, assume $p(k)$, and prove $p(k+1)$, saying where you use the induction hypothesis.
4. Conclude that $p(n)$ holds for all $n$.

The heart of the work is step 3, and almost always it goes the same way: write the $(k+1)$ case
so that the $k$ case appears inside it. For a sum, that means splitting off the last term,
$\sum_{i=0}^{k+1} a_i = \sum_{i=0}^{k} a_i + a_{k+1}$. For a power, $2^{k+1} = 2 \cdot 2^k$. For a
factorial, $(k+1)! = (k+1) \cdot k!$. For a binomial coefficient, Pascal's rule.

This works because these objects are *defined recursively*: a sum, a power and a factorial are each
given by a value at $0$ and a rule for getting from $k$ to $k+1$. Induction is the method of proof
that matches definition by recursion.

## Worked examples

**Example.** For all $n \in \mathbb{N}$, $\sum_{i=0}^{n} i = \frac{n(n+1)}{2}$.

*Base case.* For $n = 0$ both sides are $0$.

*Induction step.* Suppose $\sum_{i=0}^{k} i = \frac{k(k+1)}{2}$. Then
$$\sum_{i=0}^{k+1} i = \sum_{i=0}^{k} i + (k+1) = \frac{k(k+1)}{2} + (k+1) = \frac{(k+1)(k+2)}{2},$$
which is the statement for $k+1$. By induction, the formula holds for all $n$.

**Example.** For all $n \in \mathbb{N}$, $3 \mid n^3 + 2n$.

*Base case.* $0^3 + 2 \cdot 0 = 0 = 3 \cdot 0$.

*Induction step.* Suppose $k^3 + 2k = 3c$ for some integer $c$. Expanding,
$$(k+1)^3 + 2(k+1) = (k^3 + 2k) + 3(k^2 + k + 1) = 3(c + k^2 + k + 1),$$
so $3$ divides it. Notice how the hypothesis was used: expand the new expression and look for the
old one inside it.

**Example (an inequality).** For all $n \ge 3$, $2n + 1 < 2^n$.

*Base case.* $n = 3$: $7 < 8$.

*Induction step.* Let $k \ge 3$ and suppose $2k + 1 < 2^k$. Then
$$2(k+1) + 1 = (2k + 1) + 2 < 2^k + 2 \le 2^k + 2^k = 2^{k+1},$$
using $2 \le 2^k$, which holds since $k \ge 1$. Inequality steps rarely come out exactly; you look for
a little slack, here the fact that $2^k$ is at least $2$.

## Factorials and binomial coefficients

**Definition.** The *factorial* is defined by $0! = 1$ and $(n+1)! = (n+1) \cdot n!$.

**Definition.** The *binomial coefficient* $\binom{n}{k}$ is the number of $k$-element subsets of
an $n$-element set. It satisfies $\binom{n}{0} = 1$, $\binom{0}{k+1} = 0$ and *Pascal's rule*
$$\binom{n+1}{k+1} = \binom{n}{k} + \binom{n}{k+1},$$
and these three equations determine every value, so they can serve as the definition. Pascal's
rule has a counting reason: fix one element $x$ of an $(n+1)$-element set. A $(k+1)$-element subset
either contains $x$ (choose the other $k$ elements from the remaining $n$) or does not (choose all
$k+1$ from the remaining $n$).

Pascal's rule is what makes induction work for binomial coefficients: it rewrites a coefficient in
row $n+1$ in terms of row $n$. The hockey-stick identity
$$\sum_{i=0}^{n} \binom{i+k}{k} = \binom{n+k+1}{k+1}$$
is proved by induction on $n$, with $k$ held fixed: the step adds one term to the left and applies
Pascal's rule once on the right.

## Common mistakes

**Careful.** Assuming what you want to prove. The induction hypothesis is $p(k)$ for one fixed
$k$, not "$p(n)$ for all $n$". If your step never uses $p(k)$ in a substantial way, or uses
$p(k+1)$, something is wrong.

**Careful.** Skipping the base case. Every step can be valid while the statement is false: "$n = n + 1$
for all $n$" has a perfectly good induction step ($k = k+1$ implies $k+1 = k+2$) and no base case.

**Careful.** A step that silently needs $k$ large. The classic false proof that "all horses are the
same colour" has a step from $k$ to $k+1$ that only works for $k \ge 2$, but the base case is $k = 1$.
When your step uses a fact like $k \ge 1$, the base case must be where that fact starts to hold.

> Induction checks a formula; it does not find one. Guessing the formula is a separate job.

## Try on paper

1. Prove that $\sum_{i=0}^{n} i^3 = \left(\frac{n(n+1)}{2}\right)^2$ for all $n \in \mathbb{N}$.
2. Prove that $6 \mid n^3 - n$ for all $n \in \mathbb{N}$.
3. Prove that $n^2 \le 2^n$ for all $n \ge 4$. Where does your step use $n \ge 4$? Is the claim true for $n = 3$?
4. Prove that $\sum_{k=0}^{n} \binom{n}{k} = 2^n$ using Pascal's rule and induction on $n$.
5. Find and prove a formula for $\sum_{i=1}^{n} \frac{1}{i(i+1)}$.
6. Find the error: "Every finite set of people all have the same age. A set of $1$ person does.
   Given $k+1$ people, remove one: the other $k$ share an age; remove another: those $k$ share an
   age too; so all $k+1$ do."
