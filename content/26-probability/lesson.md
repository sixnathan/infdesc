## The idea

Probability puts a number on uncertainty. Before you can say "the chance of rolling a total of 7
with two dice is $\frac{1}{6}$", you have to say what the possible outcomes are and how likely each
one is. Once that is fixed, probability is a branch of mathematics like any other: definitions,
axioms, and theorems proved from them (Book, Chapter 11).

This world works in the simplest setting: a finite set of outcomes, all equally likely. There,
probability is counting with a denominator, and every rule you meet is a counting principle in
disguise. The rules themselves, though, are proved from a few axioms, so they hold in every
probability space.

## Definitions

**Definition.** A *sample space* is a nonempty set $\Omega$ of *outcomes*. An *event* is a subset
$A \subseteq \Omega$. When $\Omega$ is finite and all outcomes are equally likely, the
*probability* of $A$ is
$$\mathbb{P}[A] = \frac{|A|}{|\Omega|}.$$

Rolling two dice: $\Omega = [6] \times [6]$, with 36 outcomes. The event "the total is 7" is
$\{(1,6), (2,5), (3,4), (4,3), (5,2), (6,1)\}$, so its probability is $\frac{6}{36} = \frac{1}{6}$.

Logical words become set operations. "$A$ or $B$" is $A \cup B$, "$A$ and $B$" is $A \cap B$,
"not $A$" is the *complement* $A^c = \Omega \setminus A$. Events are *mutually exclusive*
(disjoint) if $A \cap B = \varnothing$. The *sure event* is $\Omega$ and the *impossible event* is
$\varnothing$.

The uniform probability satisfies the *axioms* of a probability measure:

- $\mathbb{P}[A] \ge 0$ for every event $A$;
- $\mathbb{P}[\Omega] = 1$;
- if $A \cap B = \varnothing$ then $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B]$.

The book's general definition allows unequal outcome probabilities and countably many disjoint
events, but these three facts are all the proofs below use.

## Consequences of the axioms

**Theorem.** For all events $A, B$:

1. $\mathbb{P}[A^c] = 1 - \mathbb{P}[A]$, and so $\mathbb{P}[\varnothing] = 0$ and $\mathbb{P}[A] \le 1$;
2. if $A \subseteq B$ then $\mathbb{P}[A] \le \mathbb{P}[B]$;
3. $\mathbb{P}[A] = \mathbb{P}[A \cap B] + \mathbb{P}[A \cap B^c]$;
4. $\mathbb{P}[A \cup B] = \mathbb{P}[A] + \mathbb{P}[B] - \mathbb{P}[A \cap B]$;
5. $\mathbb{P}[A \cup B] \le \mathbb{P}[A] + \mathbb{P}[B]$.

**Proof.** The strategy each time is to cut an event into disjoint pieces and add. (1) $A$ and
$A^c$ are disjoint with union $\Omega$, so $\mathbb{P}[A] + \mathbb{P}[A^c] = 1$; then use
$\mathbb{P}[A^c] \ge 0$. (2) $B$ is the disjoint union of $A$ and $B \cap A^c$, and the second piece
has nonnegative probability. (3) Every outcome of $A$ is either in $B$ or not, never both. (4) Write
$A \cup B$ as the disjoint union of $A$ and $B \cap A^c$, and use (3) on $B$ to replace
$\mathbb{P}[B \cap A^c]$ by $\mathbb{P}[B] - \mathbb{P}[A \cap B]$. (5) Drop the term
$\mathbb{P}[A \cap B] \ge 0$ from (4).

Part (3) is the simplest case of the *law of total probability*: if $B_1, \ldots, B_n$ partition
$\Omega$, then $\mathbb{P}[A] = \sum_{i=1}^{n} \mathbb{P}[A \cap B_i]$.

## Conditional probability and independence

**Definition.** If $\mathbb{P}[B] > 0$, the probability of $A$ *given* $B$ is
$$\mathbb{P}[A \mid B] = \frac{\mathbb{P}[A \cap B]}{\mathbb{P}[B]}.$$
Knowing that $B$ happened shrinks the sample space to $B$; in the uniform case
$\mathbb{P}[A \mid B] = |A \cap B| / |B|$.

Multiplying out gives the *multiplication rule* $\mathbb{P}[A \cap B] = \mathbb{P}[A \mid B]\,\mathbb{P}[B]$.
Using it both ways round, $\mathbb{P}[A \mid B]\,\mathbb{P}[B] = \mathbb{P}[B \mid A]\,\mathbb{P}[A]$,
which is **Bayes's theorem**:
$$\mathbb{P}[A \mid B] = \frac{\mathbb{P}[B \mid A]\,\mathbb{P}[A]}{\mathbb{P}[B]}.$$

**Definition.** Events $A$ and $B$ are *independent* if $\mathbb{P}[A \cap B] = \mathbb{P}[A]\,\mathbb{P}[B]$.
When $\mathbb{P}[B] > 0$ this says $\mathbb{P}[A \mid B] = \mathbb{P}[A]$: learning $B$ does not
change the chance of $A$.

**Theorem.** If $A$ and $B$ are independent, so are $A$ and $B^c$, and so are $A^c$ and $B^c$.

**Proof.** By (3), $\mathbb{P}[A \cap B^c] = \mathbb{P}[A] - \mathbb{P}[A]\,\mathbb{P}[B] = \mathbb{P}[A](1 - \mathbb{P}[B]) = \mathbb{P}[A]\,\mathbb{P}[B^c]$.
Applying the same argument to the independent pair $B^c, A$ shows that $B^c$ and $A^c$ are independent.

## Random variables and expectation

**Definition.** A *random variable* is a function $X : \Omega \to \mathbb{R}$. On a finite uniform
space its *expectation* is its average value,
$$\mathbb{E}[X] = \frac{1}{|\Omega|} \sum_{\omega \in \Omega} X(\omega).$$

**Theorem (linearity).** $\mathbb{E}[X + Y] = \mathbb{E}[X] + \mathbb{E}[Y]$ and
$\mathbb{E}[cX] = c\,\mathbb{E}[X]$, for any random variables $X, Y$ and constant $c$. No
independence is needed: it is just that sums can be split and constants pulled out.

The *indicator* $\mathbf{1}_A$ of an event is $1$ on $A$ and $0$ off it. Summing it over $\Omega$
counts $A$, so $\mathbb{E}[\mathbf{1}_A] = \mathbb{P}[A]$. Indicators and linearity together make the
most useful trick in the subject: to find the expected number of events that happen, add their
probabilities.

## Worked examples

**Example.** A test for a disease that 1 in 100 people have is positive for 99% of the ill and for
5% of the healthy. Let $D$ be "ill" and $T$ "tests positive". By total probability,
$\mathbb{P}[T] = 0.99 \cdot 0.01 + 0.05 \cdot 0.99 = 0.0594$, and by Bayes
$$\mathbb{P}[D \mid T] = \frac{0.99 \cdot 0.01}{0.0594} = \frac{1}{6}.$$
Five out of six positive tests are false alarms, because healthy people vastly outnumber ill ones.

**Example.** Draw two cards from a deck without replacement. The chance both are aces is, by the
multiplication rule, $\frac{4}{52} \cdot \frac{3}{51} = \frac{1}{221}$.

**Example.** Shuffle $n$ letters into $n$ envelopes at random. Let $A_i$ be the event that letter
$i$ lands in its own envelope; $\mathbb{P}[A_i] = \frac{1}{n}$. The number of correct letters is
$\sum_i \mathbf{1}_{A_i}$, so its expectation is $n \cdot \frac{1}{n} = 1$, even though the events
$A_i$ are far from independent.

## Common mistakes

- Confusing $\mathbb{P}[A \mid B]$ with $\mathbb{P}[B \mid A]$, as in the test example.
- Confusing independent with disjoint. Disjoint events of positive probability are never
  independent: if one happens the other cannot.
- Assuming outcomes are equally likely when they are not. The totals $2, \ldots, 12$ of two dice
  are not equally likely; the 36 ordered pairs are.
- Adding probabilities of events that overlap. Use inclusion–exclusion, or the union bound if an
  upper bound is enough.
- Thinking pairwise independence of three events gives $\mathbb{P}[A \cap B \cap C] = \mathbb{P}[A]\,\mathbb{P}[B]\,\mathbb{P}[C]$. It does not (exercise 5).

## Try on paper

1. Two fair dice are rolled. Find the probability that the total is 8, and the probability that the
   total is 8 given that at least one die shows a 6.
2. Prove $\mathbb{P}[A \cap B] \ge \mathbb{P}[A] + \mathbb{P}[B] - 1$ for all events $A, B$.
3. Prove the union bound for $n$ events, $\mathbb{P}[A_1 \cup \cdots \cup A_n] \le \sum_{i=1}^{n} \mathbb{P}[A_i]$,
   by induction on $n$.
4. Show that if $\mathbb{P}[A] > 0$ and $\mathbb{P}[B] > 0$ and $A, B$ are disjoint, then $A$ and $B$
   are not independent.
5. Flip two fair coins. Let $A$ be "the first is heads", $B$ "the second is heads" and $C$ "the two
   agree". Show that each pair is independent but $\mathbb{P}[A \cap B \cap C] \ne \mathbb{P}[A]\,\mathbb{P}[B]\,\mathbb{P}[C]$.
6. A fair coin is flipped $n$ times. Use indicators to show the expected number of heads is
   $\frac{n}{2}$, and the expected number of positions $i$ where flips $i$ and $i + 1$ are both heads is
   $\frac{n-1}{4}$.
