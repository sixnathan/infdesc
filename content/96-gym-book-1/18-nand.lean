import GameKit
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod

/-!
---
id: gym-book-1.nand
title: "The Sheffer stroke"
difficulty: 1
tags: logic equivalence connectives
needs: numbers
---

# Intro

The book's operator $p \uparrow q$ ('nand') is true exactly when $p$ and $q$ are not both true; here it is `nand p q`, defined as `¬(p ∧ q)`.
-/

/-- `nand p q` ($p \uparrow q$) holds when `p` and `q` are not both true. -/
def nand (p q : Prop) : Prop := ¬(p ∧ q)

/-- $p \uparrow p \equiv \neg p$, $p \vee q \equiv (p \uparrow p) \uparrow (q \uparrow q)$, $p \wedge q \equiv (p \uparrow q) \uparrow (p \uparrow q)$, and $p \Rightarrow q \equiv p \uparrow (q \uparrow q)$. (Book, Exercise 1.E.17) -/
theorem book1_nand (p q : Prop) : (nand p p ↔ ¬p) ∧ (p ∨ q ↔ nand (nand p p) (nand q q)) ∧
    (p ∧ q ↔ nand (nand p q) (nand p q)) ∧ ((p → q) ↔ nand p (nand q q)) := by
  hint (hidden := true) "Each equivalence follows from $p \\uparrow p \\equiv \\neg p$ and de Morgan's laws. Once `nand` is unfolded it is pure propositional logic."
  hint (hidden := true) "Try `unfold nand`, then `tauto`."
  unfold nand
  tauto

/-!
# On paper
First, $p \uparrow p = \neg(p \wedge p) \equiv \neg p$. Then
$(p \uparrow p) \uparrow (q \uparrow q) \equiv \neg(\neg p \wedge \neg q) \equiv p \vee q$ by de Morgan's law and double negation. Next, $x \uparrow x \equiv \neg x$ with $x = p \uparrow q$ gives $(p \uparrow q) \uparrow (p \uparrow q) \equiv \neg\neg(p \wedge q) \equiv p \wedge q$. Finally $p \uparrow (q \uparrow q) \equiv \neg(p \wedge \neg q) \equiv \neg p \vee q \equiv p \Rightarrow q$. So $\uparrow$ alone expresses $\neg$, $\vee$, $\wedge$ and $\Rightarrow$.
-/
