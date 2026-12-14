## The idea

Every proof is assembled from a handful of logical moves. Before we can prove anything about numbers or sets, we need to know what those moves are and why they are valid. Propositional logic (Book, Section 1.1) studies statements built from simpler statements with the words *and*, *or*, *not* and *if… then*. It ignores what the basic statements are about and asks only how the truth of a compound statement depends on the truth of its parts.

The payoff is practical. Once you can see the logical shape of a statement, you usually know how its proof must begin: the shape of what you want tells you how to start, and the shape of what you know tells you how to use it.

## Propositions and connectives

**Definition.** A *proposition* is a statement that is either true or false, such as "$7$ is prime" or "$2 + 2 = 5$". We use letters $p, q, r, \dots$ as *propositional variables* standing for arbitrary propositions.

**Definition.** From propositions $p$ and $q$ we build:
- the *conjunction* $p \wedge q$ ("$p$ and $q$"), true when both are true;
- the *disjunction* $p \vee q$ ("$p$ or $q$"), true when at least one is true, possibly both;
- the *implication* $p \Rightarrow q$ ("if $p$ then $q$"), false only when $p$ is true and $q$ is false;
- the *negation* $\neg p$ ("not $p$"), true exactly when $p$ is false.

We also use the symbol $\bot$ for a *contradiction*, a proposition that is always false. In fact $\neg p$ can be taken to mean $p \Rightarrow \bot$: to say $p$ is false is to say that $p$ leads to absurdity.

**Careful.** Mathematical "or" is inclusive: $p \vee q$ is true when both are true. And $p \Rightarrow q$ says nothing about cause; it is true whenever $p$ is false. "If $1 = 2$ then the moon is cheese" is a true implication. Such implications are called *vacuously true*.

## Introduction and elimination

For each connective there are two questions. How do I *prove* a statement of this shape (an *introduction* rule)? And how do I *use* one I already know (an *elimination* rule)? The book phrases the answers as proof strategies.

- **To prove $p \wedge q$:** prove $p$, then prove $q$. **To use $p \wedge q$:** you may use $p$, and you may use $q$.
- **To prove $p \vee q$:** prove $p$, or prove $q$; you choose. **To use $p \vee q$:** split into cases. Prove the goal assuming $p$, and again assuming $q$. This is *proof by cases*.
- **To prove $p \Rightarrow q$:** assume $p$ and prove $q$. **To use $p \Rightarrow q$:** if you also know $p$, conclude $q$. This is *modus ponens*.
- **To prove $\neg p$:** assume $p$ and derive a contradiction. **To use $\neg p$:** if you also know $p$, you have a contradiction.
- **To use $\bot$:** from a contradiction, conclude anything. This is the *principle of explosion*.

Each rule is justified by the meaning of the connective. Take proof by cases: if $p \vee q$ is true then one of $p$, $q$ is true, and whichever it is, one of our two arguments applies. Or explosion: an implication from a false premise is vacuously true, and a contradiction is a false premise.

## Excluded middle and proof by contradiction

One more principle is not an introduction or elimination rule for any single connective.

**Theorem (law of excluded middle).** For every proposition $p$, the proposition $p \vee \neg p$ is true.

Using it is a case split on any proposition you like, even one that appears nowhere in your hypotheses. It also justifies a strategy you will use constantly.

**Theorem (proof by contradiction).** To prove $p$, it suffices to assume $\neg p$ and derive a contradiction.

**Proof.** Suppose $\neg p$ leads to a contradiction, that is, $\neg\neg p$. By excluded middle, $p$ or $\neg p$. In the first case we are done. In the second, $\neg p$ and $\neg\neg p$ together are a contradiction, so $p$ follows by explosion.

**Careful.** Proving a negation and proof by contradiction look alike but are different. To prove $\neg p$ you assume $p$ and reach $\bot$; that is simply what $\neg p$ means. To prove $p$ by contradiction you assume $\neg p$ and reach $\bot$; that step needs excluded middle. Some logicians (*intuitionists*) reject excluded middle, and in their logic $\neg\neg p \Rightarrow p$ is not provable.

## Truth tables and tautologies

**Definition.** A propositional formula is a *tautology* if it is true for every assignment of truth values to its variables.

A *truth table* lists every assignment and the resulting value, so it checks tautologies mechanically: a formula with $n$ variables has $2^n$ rows. Here are the four connectives (T for true, F for false):

| $p$ | $q$ | $p \wedge q$ | $p \vee q$ | $p \Rightarrow q$ | $\neg p$ |
|---|---|---|---|---|---|
| T | T | T | T | T | F |
| T | F | F | T | F | F |
| F | T | F | T | T | T |
| F | F | F | F | T | T |

For example $p \vee \neg p$ has two rows, and both give true, so it is a tautology.

> Truth tables decide whether a formula is a tautology. Proof strategies explain why.

## Worked examples

**Example.** Show that $(p \Rightarrow q) \wedge (q \Rightarrow r)$ implies $p \Rightarrow r$.

Assume $p \Rightarrow q$ and $q \Rightarrow r$. To prove $p \Rightarrow r$, assume $p$. By modus ponens $q$, and by modus ponens again $r$. Notice how the statement dictated each step: an implication to prove meant "assume", a conjunction known meant "use both halves".

**Example.** Show that $\neg(p \wedge q)$ implies $\neg p \vee \neg q$ (one of *De Morgan's laws*).

Here we cannot immediately pick a side of the disjunction, because which side is true depends on $p$. So split by excluded middle. If $\neg p$, the left side holds. If $p$, we show $\neg q$: assuming $q$ gives $p \wedge q$, contradicting the hypothesis. This is the boss level; the key idea is that a case split can come from excluded middle rather than from a hypothesis.

**Example.** Is $(p \Rightarrow q) \Rightarrow (q \Rightarrow p)$ a tautology?

No. Take $p$ false and $q$ true. Then $p \Rightarrow q$ is true but $q \Rightarrow p$ is false, so the whole implication is false. One row of the truth table is enough to refute a claimed tautology.

## Common mistakes

**Careful.** Proving $p \vee q$ by choosing a side too early. If you choose $p$ and $p$ turns out not to follow, you are stuck. Often you must first split into cases and choose a side in each.

**Careful.** Confusing an implication with its converse. Knowing $p \Rightarrow q$ and $q$ tells you nothing about $p$; this mistake is called *affirming the consequent*.

**Careful.** Forgetting what you know in each case. In a proof by cases every hypothesis you had before the split remains available in both cases.

## Try on paper

1. Prove that $p \Rightarrow (q \Rightarrow p)$ is a tautology, once with a truth table and once with proof strategies.
2. Prove that $(p \Rightarrow r) \wedge (q \Rightarrow r)$ implies $(p \vee q) \Rightarrow r$.
3. Prove $p \vee (q \wedge r) \Rightarrow (p \vee q) \wedge (p \vee r)$, and then its converse.
4. Prove $\neg p \vee \neg q \Rightarrow \neg(p \wedge q)$ without using excluded middle.
5. Decide whether $((p \Rightarrow q) \Rightarrow r) \Rightarrow (p \Rightarrow (q \Rightarrow r))$ is a tautology. Is the converse one?
6. Show that $\neg\neg(p \vee \neg p)$ can be proved without excluded middle. (Hint: assume $\neg(p \vee \neg p)$ and first derive $\neg p$.)
