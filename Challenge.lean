module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Erdős Problem #264 (`erdos_264.variants.example`) — Palomar Challenge

States Erdős's (1975) theorem that `a n = 2 ^ (2 ^ n)` is an irrationality sequence, matching
Google DeepMind's `FormalConjectures/ErdosProblems/264.lean` verbatim.
-/

@[expose] public section

namespace Erdos264

/--
A sequence $a_n$ of integers is called an irrationality sequence if for every bounded sequence of
integers $b_n$ with $a_n + b_n \neq 0$ and $b_n \neq 0$ for all $n$, the sum
$$
  \sum \frac{1}{a_n + b_n}
$$
is irrational.
-/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

/--
One example is $2^{2^n}$.
-/
theorem erdos_264.variants.example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n)) := by
  sorry

end Erdos264
