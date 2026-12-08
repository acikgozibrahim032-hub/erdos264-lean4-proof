module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Erdős Problem #264 (`erdos_264.variants.example`): $2^{2^n}$ Is an Irrationality Sequence

Formalizes Erdős's (1975) theorem that `a n = 2 ^ (2 ^ n)` is an irrationality sequence:
for every bounded sequence `b : ℕ → ℤ` with `2^(2^n) + b n ≠ 0` and `b n ≠ 0` for all `n`,
the series
  `∑' n, (1 : ℝ) / ((2 ^ (2 ^ n) : ℤ) + b n)`
is irrational.

## Proof Architecture
1. **Tail Denominator Product (`D N`):**
   Assuming the sum equals `p / q` (`q > 0`), set `c n := (2 ^ (2 ^ n) : ℤ) + b n` and
   `D N := (q : ℤ) * ∏ k ∈ Finset.range (N + 1), |c k|`. For `N ≥ N₀` (where `c n > 0`),
   the scaled tail
     `T N := (D N : ℝ) * ∑' k, (1 : ℝ) / (c (N + 1 + k) : ℝ)`
   is a positive integer satisfying the exact recurrence `T (N + 1) = c (N + 1) * T N - D N`.
2. **Uniform Bound on `D N / c (N + 1)`:**
   Using the elementary 5-line induction `∏ m ∈ Finset.range n, (1 + 1 / 2 ^ (m + 2)) ≤ 4 - 2 / 2 ^ n`,
   we bound `D N / c (N + 1) ≤ M` uniformly for all `N ≥ N₀` without `log`, `exp`, or infinite products.
3. **Eventually Constant Scaled Tail (`T (N + 1) = T N`):**
   Comparing `T (N + 1)` and `T N` via `|c (N + 1)^2 - c (N + 2)| / c (N + 2) = O(B / 2^(2^(N + 1)))`
   and the geometric tail bound gives `|T (N + 1) - T N| < 1` for all large `N`. Since both are
   integers, `T (N + 1) = T N = T (N + 2) > 0`.
4. **Sylvester-Recurrence Contradiction:**
   From `T (N + 1) = T N` and `T (N + 2) = T (N + 1)` we deduce
     `c (N + 2) - 1 = c (N + 1) * (c (N + 1) - 1)`,
   which simplifies to
     `(2 * b (N + 1) - 1) * 2 ^ (2 ^ (N + 1)) = b (N + 2) - b (N + 1) ^ 2 + b (N + 1) - 1`.
   Since `2 * b (N + 1) - 1` is odd, `|2 * b (N + 1) - 1| ≥ 1`, forcing
   `2 ^ (2 ^ (N + 1)) ≤ (B + 1) ^ 2`, contradicting `N` sufficiently large.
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

Matches `Erdos264.IsIrrationalitySequence` in `google-deepmind/formal-conjectures` verbatim.
-/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

private lemma two_pow_sum_range (N : ℕ) :
    ∏ k ∈ Finset.range (N + 1), (2 : ℝ) ^ (2 ^ k) = (2 : ℝ) ^ (2 ^ (N + 1) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    have h1 : 1 ≤ 2 ^ (N + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (N + 2) = 2 ^ (N + 1) + 2 ^ (N + 1) := by ring
    omega

private lemma prod_one_add_inv_pow_le (m : ℕ) :
    ∏ j ∈ Finset.range m, ((1 : ℝ) + 1 / (2 : ℝ) ^ (j + 2)) ≤ 4 - 2 / (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hfac_nonneg : (0 : ℝ) ≤ 1 + 1 / (2 : ℝ) ^ (m + 2) := by positivity
    have hmul : (∏ j ∈ Finset.range m, ((1 : ℝ) + 1 / (2 : ℝ) ^ (j + 2))) *
        (1 + 1 / (2 : ℝ) ^ (m + 2)) ≤
        (4 - 2 / (2 : ℝ) ^ m) * (1 + 1 / (2 : ℝ) ^ (m + 2)) :=
      mul_le_mul_of_nonneg_right ih hfac_nonneg
    have hpow : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
    have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hstep : (4 - 2 / (2 : ℝ) ^ m) * (1 + 1 / (2 : ℝ) ^ (m + 2)) ≤
        4 - 2 / (2 : ℝ) ^ (m + 1) := by
      rw [hpow, hpow1]
      have hdiff : (4 - 2 / (2 * (2 : ℝ) ^ m)) -
          (4 - 2 / (2 : ℝ) ^ m) * (1 + 1 / (4 * (2 : ℝ) ^ m)) =
          1 / (2 * ((2 : ℝ) ^ m) ^ 2) := by
        field_simp
        ring
      have hnn : (0 : ℝ) ≤ 1 / (2 * ((2 : ℝ) ^ m) ^ 2) := by positivity
      linarith
    exact le_trans hmul hstep

private lemma nat_le_two_pow (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

private lemma two_mul_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have : 2 ≤ 2 ^ m := le_trans (by omega) ih
    calc 2 * (m + 1) = 2 * m + 2 := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih this
      _ = 2 ^ (m + 1) := by ring

private lemma four_mul_pow_le_two_pow_two_pow (B : ℕ) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ k ≥ N₁, (4 : ℝ) * B * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ k) := by
  refine ⟨max 2 (B + 4), le_max_left _ _, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkB : B + 4 ≤ k := le_trans (le_max_right _ _) hk
  have h2k_ge : 2 * k ≤ 2 ^ k := two_mul_le_two_pow hk2
  have h4B : 4 * B ≤ 2 ^ k := by
    have hBk : B + 2 < 2 ^ (B + 2) := Nat.lt_two_pow_self
    have h4 : 4 * (B + 2) ≤ 4 * 2 ^ (B + 2) := Nat.mul_le_mul_left 4 (le_of_lt hBk)
    have hpow : 4 * 2 ^ (B + 2) = 2 ^ (B + 4) := by ring
    have hmono : 2 ^ (B + 4) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hkB
    omega
  have hnat : 4 * B * 2 ^ k ≤ 2 ^ (2 ^ k) := by
    calc 4 * B * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h4B
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) h2k_ge
  exact_mod_cast hnat

private lemma two_pow_add_le (a k : ℕ) : 2 ^ a + k ≤ 2 ^ (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ (a + k) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (a + (k + 1)) = 2 ^ (a + k) + 2 ^ (a + k) := by
      rw [show a + (k + 1) = (a + k) + 1 by omega]; ring
    omega

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i < n, 0 ≤ f i) (hfg : ∀ i < n, f i ≤ g i) :
    ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hfn : 0 ≤ f n := hf n (Nat.lt_succ_self n)
    have hgn : f n ≤ g n := hfg n (Nat.lt_succ_self n)
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, f i :=
      Finset.prod_nonneg fun i hi => hf i (Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self n))
    exact mul_le_mul (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hfg i (Nat.lt_succ_of_lt hi)))
      hgn hfn (le_trans hprod_nn (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hfg i (Nat.lt_succ_of_lt hi))))

private lemma abs_two_mul_sub_one_ge_one (z : ℤ) : (1 : ℤ) ≤ |2 * z - 1| := by
  rcases le_or_gt (2 * z - 1) 0 with h | h
  · rw [abs_of_nonpos h]; omega
  · rw [abs_of_pos h]; omega

set_option maxHeartbeats 800000 in
/--
One example is $2^{2^n}$.

Proved unconditionally via Erdős's (1975) scaled-tail / Sylvester-recurrence argument.
Matches `Erdos264.erdos_264.variants.example` in `google-deepmind/formal-conjectures` verbatim.
-/
theorem erdos_264.variants.example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n)) := by
  intro b hBabove hBbelow hne0 _hb0
  -- Extract a uniform bound `B : ℕ` on `|b n|`.
  rcases hBabove with ⟨M_hi, hM_hi⟩
  rcases hBbelow with ⟨M_lo, hM_lo⟩
  set B : ℕ := max M_hi.natAbs M_lo.natAbs + 1
  have hb_bound : ∀ n : ℕ, |b n| ≤ (B : ℤ) := by
    intro n
    have hhi : b n ≤ M_hi := hM_hi ⟨n, rfl⟩
    have hlo : M_lo ≤ b n := hM_lo ⟨n, rfl⟩
    have h1 : b n ≤ (B : ℤ) := by
      have : M_hi ≤ (M_hi.natAbs : ℤ) := Int.le_natAbs
      omega
    have h2 : -(B : ℤ) ≤ b n := by
      have : -(M_lo.natAbs : ℤ) ≤ M_lo := by
        cases M_lo with
        | ofNat n => simp
        | negSucc n => simp; omega
      omega
    exact abs_le.mpr ⟨h2, h1⟩
  have hB_pos : 0 < B := by dsimp [B]; omega
  set c : ℕ → ℤ := fun n => (2 ^ (2 ^ n) : ℤ) + b n
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := by
    intro n h0
    exact hne0 ⟨n, h0⟩
  -- Choose `N₁ ≥ 2` such that `4 * B * 2^k ≤ 2^(2^k)` for all `k ≥ N₁`.
  obtain ⟨N₁, hN₁_ge2, hN₁_ineq⟩ := four_mul_pow_le_two_pow_two_pow B
  -- Basic lower/upper bounds on `c n` for `n ≥ N₁`.
  have hc_bounds : ∀ n ≥ N₁,
      ((2 : ℝ) ^ (2 ^ n)) / 2 ≤ (c n : ℝ) ∧
      (c n : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) * (1 + 1 / (2 : ℝ) ^ (n + 2)) := by
    intro n hn
    have h4B : (4 : ℝ) * B * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) := hN₁_ineq n hn
    have hbn_abs : |(b n : ℝ)| ≤ (B : ℝ) := by
      have := hb_bound n
      exact_mod_cast this
    have hbn_le : (b n : ℝ) ≤ (B : ℝ) := (abs_le.mp hbn_abs).2
    have hbn_ge : -(B : ℝ) ≤ (b n : ℝ) := (abs_le.mp hbn_abs).1
    have hc_cast : (c n : ℝ) = (2 : ℝ) ^ (2 ^ n) + (b n : ℝ) := by
      dsimp [c]; push_cast; ring
    have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hB_le_half : (B : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) / 2 := by nlinarith
    have hB_le_shift : (B : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ (n + 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
      rw [hpow]
      linarith
    constructor
    · rw [hc_cast]; linarith
    · rw [hc_cast]
      have h1 : (2 : ℝ) ^ (2 ^ n) * (1 + 1 / (2 : ℝ) ^ (n + 2)) =
          (2 : ℝ) ^ (2 ^ n) + (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ (n + 2) := by ring
      linarith
  have hc_pos : ∀ n ≥ N₁, (0 : ℤ) < c n := by
    intro n hn
    have h := (hc_bounds n hn).1
    have hpos : (0 : ℝ) < (c n : ℝ) := lt_of_lt_of_le (by positivity) h
    exact_mod_cast hpos
  -- Summability of `1 / c n`.
  have hsummable : Summable (fun n : ℕ => (1 : ℝ) / (c n : ℝ)) := by
    rw [← summable_nat_add_iff N₁]
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      ((summable_geometric_two).mul_left 2)
    · have hpos : (0 : ℝ) < (c (k + N₁) : ℝ) := by
        exact_mod_cast hc_pos (k + N₁) (by omega)
      positivity
    · have hlo := (hc_bounds (k + N₁) (by omega)).1
      have h2_ge : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (k + N₁)) := by
        have hk_le : k ≤ 2 ^ (k + N₁) := le_trans (Nat.le_add_right k N₁) (le_of_lt Nat.lt_two_pow_self)
        exact pow_le_pow_right₀ (by norm_num) hk_le
      have hhalf : (2 : ℝ) ^ k / 2 ≤ (c (k + N₁) : ℝ) := by linarith
      have hpos_lhs : (0 : ℝ) < (2 : ℝ) ^ k / 2 := by positivity
      have hinv := one_div_le_one_div_of_le hpos_lhs hhalf
      have hrhs : (1 : ℝ) / ((2 : ℝ) ^ k / 2) = 2 * ((1 / 2 : ℝ) ^ k) := by
        rw [one_div_pow]
        field_simp
      linarith
  -- Assume for contradiction that the sum is rational `p / q` (`q > 0`).
  intro hrat
  rcases hrat with ⟨r, hr⟩
  set p : ℤ := r.num
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hsum_eq : ∑' n, (1 : ℝ) / (c n : ℝ) = (p : ℝ) / (q : ℝ) := by
    have hr' : (r : ℝ) = ∑' n, (1 : ℝ) / (c n : ℝ) := by simpa [c] using hr
    rw [← hr']
    exact_mod_cast (Rat.num_div_den r).symm
  -- Define the positive integer denominator product `D N = q * ∏_{k ≤ N} |c k|`.
  let D : ℕ → ℤ := fun N => (q : ℤ) * ∏ k ∈ Finset.range (N + 1), |c k|
  have hD_pos : ∀ N, (0 : ℤ) < D N := by
    intro N
    dsimp only [D]
    refine mul_pos (by exact_mod_cast hq_pos) ?_
    refine Finset.prod_pos fun k _ => abs_pos.mpr (hc_ne k)
  have hD_succ : ∀ N ≥ N₁, D (N + 1) = c (N + 1) * D N := by
    intro N hN
    dsimp only [D]
    rw [Finset.prod_range_succ, abs_of_pos (hc_pos (N + 1) (by omega))]
    ring
  -- Define the integer scaled tail `T N` via `D N * (p/q - ∑_{k ≤ N} 1/c k)`.
  have hT_int : ∀ N, ∃ t : ℤ,
      (t : ℝ) = (D N : ℝ) * ∑' k, (1 : ℝ) / (c (N + 1 + k) : ℝ) := by
    intro N
    have hsplit : ∑' n, (1 : ℝ) / (c n : ℝ) =
        (∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (c k : ℝ)) +
        ∑' k, (1 : ℝ) / (c (k + (N + 1)) : ℝ) :=
      (hsummable.sum_add_tsum_nat_add (N + 1)).symm
    have hshift : (∑' k, (1 : ℝ) / (c (N + 1 + k) : ℝ)) =
        ∑' k, (1 : ℝ) / (c (k + (N + 1)) : ℝ) := by
      congr 1; ext k; rw [Nat.add_comm]
    -- Each `c k` (`k ≤ N`) divides `D N`, so `D N / c k` is an integer.
    have hdvd_k : ∀ k ∈ Finset.range (N + 1), c k ∣ D N := by
      intro k hk
      dsimp only [D]
      have hmem : |c k| ∣ ∏ j ∈ Finset.range (N + 1), |c j| :=
        Finset.dvd_prod_of_mem (fun j => |c j|) hk
      have hc_abs : c k ∣ |c k| := by
        rcases le_total (c k) 0 with h | h
        · rw [abs_of_nonpos h]; exact ⟨-1, by ring⟩
        · rw [abs_of_nonneg h]
      exact dvd_trans hc_abs (dvd_mul_of_dvd_right hmem (q : ℤ))
    let termInt : ℕ → ℤ := fun k => D N / c k
    have hterm_eq : ∀ k ∈ Finset.range (N + 1),
        (termInt k : ℝ) = (D N : ℝ) * ((1 : ℝ) / (c k : ℝ)) := by
      intro k hk
      have hdiv := Int.ediv_mul_cancel (hdvd_k k hk)
      have hck_ne : (c k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hc_ne k)
      have hcast : (termInt k : ℝ) * (c k : ℝ) = (D N : ℝ) := by
        dsimp [termInt]; exact_mod_cast hdiv
      rw [mul_one_div, eq_div_iff hck_ne]
      exact hcast
    refine ⟨p * (∏ k ∈ Finset.range (N + 1), |c k|) -
        ∑ k ∈ Finset.range (N + 1), termInt k, ?_⟩
    have htail : ∑' k, (1 : ℝ) / (c (N + 1 + k) : ℝ) =
        (p : ℝ) / (q : ℝ) - ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (c k : ℝ) := by
      rw [hshift]; linarith
    rw [htail, mul_sub, Finset.mul_sum]
    have hfirst : (D N : ℝ) * ((p : ℝ) / (q : ℝ)) =
        ((p * ∏ k ∈ Finset.range (N + 1), |c k| : ℤ) : ℝ) := by
      dsimp only [D]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      push_cast
      field_simp
    have hsum_eq' : ∑ k ∈ Finset.range (N + 1), (D N : ℝ) * ((1 : ℝ) / (c k : ℝ)) =
        ((∑ k ∈ Finset.range (N + 1), termInt k : ℤ) : ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun k hk => (hterm_eq k hk).symm
    push_cast
    rw [hfirst, hsum_eq']
    push_cast
    rfl
  choose T hT using hT_int
  -- Exact recurrence and positivity of `T N` for `N ≥ N₁`.
  have hT_pos : ∀ N ≥ N₁, (0 : ℤ) < T N := by
    intro N hN
    have hsumm_tail : Summable (fun k : ℕ => (1 : ℝ) / (c (N + 1 + k) : ℝ)) := by
      have := (summable_nat_add_iff (N + 1)).mpr hsummable
      simpa only [Nat.add_comm] using this
    have hterm_nn : ∀ k : ℕ, (0 : ℝ) ≤ (1 : ℝ) / (c (N + 1 + k) : ℝ) := fun k => by
      have : (0 : ℝ) < (c (N + 1 + k) : ℝ) := by exact_mod_cast hc_pos (N + 1 + k) (by omega)
      positivity
    have h0_pos : (0 : ℝ) < (1 : ℝ) / (c (N + 1 + 0) : ℝ) := by
      have : (0 : ℝ) < (c (N + 1 + 0) : ℝ) := by exact_mod_cast hc_pos (N + 1 + 0) (by omega)
      positivity
    have htsum_pos : (0 : ℝ) < ∑' k, (1 : ℝ) / (c (N + 1 + k) : ℝ) :=
      lt_of_lt_of_le h0_pos (hsumm_tail.le_tsum 0 (fun k _ => hterm_nn k))
    have hD_rpos : (0 : ℝ) < (D N : ℝ) := by exact_mod_cast hD_pos N
    have hT_rpos : (0 : ℝ) < (T N : ℝ) := by rw [hT N]; exact mul_pos hD_rpos htsum_pos
    exact_mod_cast hT_rpos
  have hT_rec : ∀ N ≥ N₁, T (N + 1) = c (N + 1) * T N - D N := by
    intro N hN
    have hsumm_tail : Summable (fun k : ℕ => (1 : ℝ) / (c (N + 1 + k) : ℝ)) := by
      have := (summable_nat_add_iff (N + 1)).mpr hsummable
      simpa only [Nat.add_comm] using this
    have hpeel : ∑' k, (1 : ℝ) / (c (N + 1 + k) : ℝ) =
        (1 : ℝ) / (c (N + 1) : ℝ) + ∑' k, (1 : ℝ) / (c (N + 1 + 1 + k) : ℝ) := by
      have h := hsumm_tail.tsum_eq_zero_add
      have hrew : (fun k => (1 : ℝ) / (c (N + 1 + (k + 1)) : ℝ)) =
          (fun k => (1 : ℝ) / (c (N + 1 + 1 + k) : ℝ)) := by
        ext k; congr 3; omega
      simpa only [Nat.add_zero, hrew] using h
    have hT_real : (T (N + 1) : ℝ) = (c (N + 1) : ℝ) * (T N : ℝ) - (D N : ℝ) := by
      rw [hT (N + 1), hT N, hD_succ N hN, hpeel]
      have hc_ne_r : (c (N + 1) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hc_ne (N + 1))
      push_cast
      field_simp
      ring
    exact_mod_cast hT_real
  -- Uniform upper bound `D N / c (N + 1) ≤ M` for all `N ≥ N₁`.
  set C₀ : ℝ := (q : ℝ) * ∏ k ∈ Finset.range N₁, (|c k| : ℝ) / (2 : ℝ) ^ (2 ^ k)
  set M : ℝ := 4 * C₀
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    refine mul_pos (Nat.cast_pos.mpr hq_pos) ?_
    refine Finset.prod_pos fun k _ => div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hc_ne k))) (by positivity)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hD_div_le : ∀ N ≥ N₁, (D N : ℝ) / (c (N + 1) : ℝ) ≤ M := by
    intro N hN
    have hD_ratio : (D N : ℝ) / (2 : ℝ) ^ (2 ^ (N + 1) - 1) =
        (q : ℝ) * ∏ k ∈ Finset.range (N + 1), (|c k| : ℝ) / (2 : ℝ) ^ (2 ^ k) := by
      rw [← two_pow_sum_range N]
      dsimp only [D]
      push_cast
      rw [Finset.prod_div_distrib, mul_div_assoc]
    have hsplit_prod : ∏ k ∈ Finset.range (N + 1), ((|c k| : ℝ) / (2 : ℝ) ^ (2 ^ k)) =
        (∏ k ∈ Finset.range N₁, ((|c k| : ℝ) / (2 : ℝ) ^ (2 ^ k))) *
        ∏ j ∈ Finset.range (N + 1 - N₁), ((|c (N₁ + j)| : ℝ) / (2 : ℝ) ^ (2 ^ (N₁ + j))) := by
      have hlen : N + 1 = N₁ + (N + 1 - N₁) := by omega
      conv_lhs => rw [hlen]
      exact Finset.prod_range_add _ N₁ (N + 1 - N₁)
    have htail_le : ∏ j ∈ Finset.range (N + 1 - N₁),
        ((|c (N₁ + j)| : ℝ) / (2 : ℝ) ^ (2 ^ (N₁ + j))) ≤ 4 := by
      have h1 : ∏ j ∈ Finset.range (N + 1 - N₁),
          ((|c (N₁ + j)| : ℝ) / (2 : ℝ) ^ (2 ^ (N₁ + j))) ≤
          ∏ j ∈ Finset.range (N + 1 - N₁), ((1 : ℝ) + 1 / (2 : ℝ) ^ (j + 2)) := by
        refine prod_range_le_prod_range (fun j _ => by positivity) (fun j _ => ?_)
        have hcp := hc_pos (N₁ + j) (by omega)
        have hup := (hc_bounds (N₁ + j) (by omega)).2
        rw [abs_of_pos (show (0 : ℝ) < (c (N₁ + j) : ℝ) by exact_mod_cast hcp)]
        rw [div_le_iff₀ (by positivity)]
        have hpow_le : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (N₁ + j + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hinv_le : (1 : ℝ) / (2 : ℝ) ^ (N₁ + j + 2) ≤ 1 / (2 : ℝ) ^ (j + 2) :=
          one_div_le_one_div_of_le (by positivity) hpow_le
        have hstep : (1 : ℝ) + 1 / (2 : ℝ) ^ (N₁ + j + 2) ≤ 1 + 1 / (2 : ℝ) ^ (j + 2) := by linarith
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N₁ + j)) by positivity]
      have h2 := prod_one_add_inv_pow_le (N + 1 - N₁)
      have h3 : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (N + 1 - N₁) := by positivity
      linarith
    have hD_le_half : (D N : ℝ) / (2 : ℝ) ^ (2 ^ (N + 1)) ≤ 2 * C₀ := by
      have hpow_split : (2 : ℝ) ^ (2 ^ (N + 1)) = 2 * (2 : ℝ) ^ (2 ^ (N + 1) - 1) := by
        have hge1 : 1 ≤ 2 ^ (N + 1) := Nat.one_le_pow _ _ (by decide)
        conv_lhs => rw [show 2 ^ (N + 1) = (2 ^ (N + 1) - 1) + 1 by omega, pow_succ']
      rw [hpow_split, div_mul_eq_div_div_swap, hD_ratio, hsplit_prod]
      have hprod_le : (q : ℝ) * ((∏ k ∈ Finset.range N₁, ((|c k| : ℝ) / (2 : ℝ) ^ (2 ^ k))) *
          ∏ j ∈ Finset.range (N + 1 - N₁), ((|c (N₁ + j)| : ℝ) / (2 : ℝ) ^ (2 ^ (N₁ + j)))) ≤
          C₀ * 4 := by
        have : (q : ℝ) * ((∏ k ∈ Finset.range N₁, ((|c k| : ℝ) / (2 : ℝ) ^ (2 ^ k))) *
            ∏ j ∈ Finset.range (N + 1 - N₁), ((|c (N₁ + j)| : ℝ) / (2 : ℝ) ^ (2 ^ (N₁ + j)))) =
            C₀ * ∏ j ∈ Finset.range (N + 1 - N₁), ((|c (N₁ + j)| : ℝ) / (2 : ℝ) ^ (2 ^ (N₁ + j))) := by
          dsimp [C₀]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left htail_le (le_of_lt hC₀_pos)
      linarith
    have hc_lo := (hc_bounds (N + 1) (by omega)).1
    have hD_nn : (0 : ℝ) ≤ (D N : ℝ) := by exact_mod_cast le_of_lt (hD_pos N)
    calc (D N : ℝ) / (c (N + 1) : ℝ)
        ≤ (D N : ℝ) / ((2 : ℝ) ^ (2 ^ (N + 1)) / 2) :=
          div_le_div_of_nonneg_left hD_nn (by positivity) hc_lo
      _ = 2 * ((D N : ℝ) / (2 : ℝ) ^ (2 ^ (N + 1))) := by ring
      _ ≤ 2 * (2 * C₀) := by linarith
      _ = M := by dsimp [M]; ring
  -- Bound the tail error `0 ≤ T N - D N / c (N + 1) ≤ 8 * M / 2^(2^(N + 1))`.
  have htail_err : ∀ N ≥ N₁,
      0 ≤ (T N : ℝ) - (D N : ℝ) / (c (N + 1) : ℝ) ∧
      (T N : ℝ) - (D N : ℝ) / (c (N + 1) : ℝ) ≤ 8 * M / (2 : ℝ) ^ (2 ^ (N + 1)) := by
    intro N hN
    have hsumm_tail : Summable (fun k : ℕ => (1 : ℝ) / (c (N + 1 + k) : ℝ)) := by
      have := (summable_nat_add_iff (N + 1)).mpr hsummable
      simpa only [Nat.add_comm] using this
    have hpeel : ∑' k, (1 : ℝ) / (c (N + 1 + k) : ℝ) =
        (1 : ℝ) / (c (N + 1) : ℝ) + ∑' k, (1 : ℝ) / (c (N + 2 + k) : ℝ) := by
      have h := hsumm_tail.tsum_eq_zero_add
      have hrew : (fun k => (1 : ℝ) / (c (N + 1 + (k + 1)) : ℝ)) =
          (fun k => (1 : ℝ) / (c (N + 2 + k) : ℝ)) := by
        ext k; congr 3; omega
      simpa only [Nat.add_zero, hrew] using h
    have hdiff_eq : (T N : ℝ) - (D N : ℝ) / (c (N + 1) : ℝ) =
        (D N : ℝ) * ∑' k, (1 : ℝ) / (c (N + 2 + k) : ℝ) := by
      rw [hT N, hpeel]; ring
    rw [hdiff_eq]
    have hsumm2 : Summable (fun k : ℕ => (1 : ℝ) / (c (N + 2 + k) : ℝ)) := by
      have := (summable_nat_add_iff (N + 2)).mpr hsummable
      simpa only [Nat.add_comm] using this
    have hD_rpos : (0 : ℝ) < (D N : ℝ) := by exact_mod_cast hD_pos N
    constructor
    · refine mul_nonneg (le_of_lt hD_rpos) ?_
      exact tsum_nonneg fun k => by
        have : (0 : ℝ) < (c (N + 2 + k) : ℝ) := by exact_mod_cast hc_pos (N + 2 + k) (by omega)
        positivity
    · have hterm_le : ∀ k : ℕ,
          (1 : ℝ) / (c (N + 2 + k) : ℝ) ≤ (2 / (2 : ℝ) ^ (2 ^ (N + 2))) * ((1 / 2 : ℝ) ^ k) := by
        intro k
        have hlo := (hc_bounds (N + 2 + k) (by omega)).1
        have hpow_ge : 2 ^ (N + 2) + k ≤ 2 ^ (N + 2 + k) := two_pow_add_le (N + 2) k
        have h2_ge : (2 : ℝ) ^ (2 ^ (N + 2)) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (N + 2 + k)) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) hpow_ge
        have hc_ge : (2 : ℝ) ^ (2 ^ (N + 2)) * (2 : ℝ) ^ k / 2 ≤ (c (N + 2 + k) : ℝ) := by linarith
        have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (N + 2)) * (2 : ℝ) ^ k / 2) hc_ge
        have hrhs : (1 : ℝ) / ((2 : ℝ) ^ (2 ^ (N + 2)) * (2 : ℝ) ^ k / 2) =
            (2 / (2 : ℝ) ^ (2 ^ (N + 2))) * ((1 / 2 : ℝ) ^ k) := by
          rw [one_div_pow]; field_simp
        linarith
      have htsum_le : ∑' k, (1 : ℝ) / (c (N + 2 + k) : ℝ) ≤ 4 / (2 : ℝ) ^ (2 ^ (N + 2)) := by
        have h := hsumm2.tsum_le_tsum hterm_le ((summable_geometric_two).mul_left _)
        rw [tsum_mul_left, tsum_geometric_two] at h
        have heq : 2 / (2 : ℝ) ^ (2 ^ (N + 2)) * 2 = 4 / (2 : ℝ) ^ (2 ^ (N + 2)) := by ring
        linarith only [h, heq]
      have hD_le_M : (D N : ℝ) ≤ M * (c (N + 1) : ℝ) := by
        have := hD_div_le N hN
        have hcp : (0 : ℝ) < (c (N + 1) : ℝ) := by exact_mod_cast hc_pos (N + 1) (by omega)
        rwa [div_le_iff₀ hcp] at this
      have hc_up : (c (N + 1) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 ^ (N + 1)) := by
        have h2 := (hc_bounds (N + 1) (by omega)).2
        have hinv_le : (1 : ℝ) / (2 : ℝ) ^ (N + 1 + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N + 1)) by positivity]
      have hsq : (2 : ℝ) ^ (2 ^ (N + 2)) = ((2 : ℝ) ^ (2 ^ (N + 1))) ^ 2 := by
        rw [← pow_mul, show 2 ^ (N + 1) * 2 = 2 ^ (N + 2) by ring]
      calc (D N : ℝ) * ∑' k, (1 : ℝ) / (c (N + 2 + k) : ℝ)
          ≤ (D N : ℝ) * (4 / (2 : ℝ) ^ (2 ^ (N + 2))) :=
            mul_le_mul_of_nonneg_left htsum_le (le_of_lt hD_rpos)
        _ ≤ (M * (c (N + 1) : ℝ)) * (4 / (2 : ℝ) ^ (2 ^ (N + 2))) :=
            mul_le_mul_of_nonneg_right hD_le_M (by positivity)
        _ ≤ (M * (2 * (2 : ℝ) ^ (2 ^ (N + 1)))) * (4 / (2 : ℝ) ^ (2 ^ (N + 2))) := by
            have h1 : M * (c (N + 1) : ℝ) ≤ M * (2 * (2 : ℝ) ^ (2 ^ (N + 1))) :=
              mul_le_mul_of_nonneg_left hc_up (le_of_lt hM_pos)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 8 * M / (2 : ℝ) ^ (2 ^ (N + 1)) := by
            rw [hsq]; field_simp; ring
  -- Bound the main-term step `|D (N + 1) / c (N + 2) - D N / c (N + 1)|`.
  have hmain_step : ∀ N ≥ N₁,
      |(D (N + 1) : ℝ) / (c (N + 2) : ℝ) - (D N : ℝ) / (c (N + 1) : ℝ)| ≤
        M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) / (2 : ℝ) ^ (2 ^ (N + 1)) := by
    intro N hN
    have hc1_pos : (0 : ℝ) < (c (N + 1) : ℝ) := by exact_mod_cast hc_pos (N + 1) (by omega)
    have hc2_pos : (0 : ℝ) < (c (N + 2) : ℝ) := by exact_mod_cast hc_pos (N + 2) (by omega)
    have hdiff_id : (D (N + 1) : ℝ) / (c (N + 2) : ℝ) - (D N : ℝ) / (c (N + 1) : ℝ) =
        ((D N : ℝ) / (c (N + 1) : ℝ)) *
          (((c (N + 1) : ℝ) ^ 2 - (c (N + 2) : ℝ)) / (c (N + 2) : ℝ)) := by
      have hDs : (D (N + 1) : ℝ) = (c (N + 1) : ℝ) * (D N : ℝ) := by
        exact_mod_cast hD_succ N hN
      rw [hDs]
      field_simp
    rw [hdiff_id, abs_mul]
    have hDdiv_nn : 0 ≤ (D N : ℝ) / (c (N + 1) : ℝ) := by
      have : (0 : ℝ) < (D N : ℝ) := by exact_mod_cast hD_pos N
      positivity
    rw [abs_of_nonneg hDdiv_nn, abs_div, abs_of_pos hc2_pos]
    have hnum_id : (c (N + 1) : ℝ) ^ 2 - (c (N + 2) : ℝ) =
        2 * (b (N + 1) : ℝ) * (2 : ℝ) ^ (2 ^ (N + 1)) + (b (N + 1) : ℝ) ^ 2 - (b (N + 2) : ℝ) := by
      dsimp only [c]
      push_cast
      have hsq : (2 : ℝ) ^ (2 ^ (N + 2)) = ((2 : ℝ) ^ (2 ^ (N + 1))) ^ 2 := by
        rw [← pow_mul, show 2 ^ (N + 1) * 2 = 2 ^ (N + 2) by ring]
      rw [hsq]
      ring
    have hb1 : |(b (N + 1) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hb_bound (N + 1)
    have hb2 : |(b (N + 2) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hb_bound (N + 2)
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N + 1)) := one_le_pow₀ (by norm_num)
    have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    have hnum_le : |(c (N + 1) : ℝ) ^ 2 - (c (N + 2) : ℝ)| ≤
        (2 * (B : ℝ) + 2 * (B : ℝ) ^ 2) * (2 : ℝ) ^ (2 ^ (N + 1)) := by
      rw [hnum_id]
      have htri1 := abs_sub (2 * (b (N + 1) : ℝ) * (2 : ℝ) ^ (2 ^ (N + 1)) + (b (N + 1) : ℝ) ^ 2) (b (N + 2) : ℝ)
      have htri2 := abs_add_le (2 * (b (N + 1) : ℝ) * (2 : ℝ) ^ (2 ^ (N + 1))) ((b (N + 1) : ℝ) ^ 2)
      have ht1 : |2 * (b (N + 1) : ℝ) * (2 : ℝ) ^ (2 ^ (N + 1))| ≤
          2 * (B : ℝ) * (2 : ℝ) ^ (2 ^ (N + 1)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (N + 1)))]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N + 1)) by positivity]
      have ht2 : |(b (N + 1) : ℝ) ^ 2| ≤ (B : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ (N + 1)) := by
        rw [abs_pow]
        have hsqB : |(b (N + 1) : ℝ)| ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith [abs_nonneg (b (N + 1) : ℝ)]
        nlinarith
      have ht3 : |(b (N + 2) : ℝ)| ≤ (B : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ (N + 1)) := by
        have : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hc2_lo := (hc_bounds (N + 2) (by omega)).1
    have hsq : (2 : ℝ) ^ (2 ^ (N + 2)) = ((2 : ℝ) ^ (2 ^ (N + 1))) ^ 2 := by
      rw [← pow_mul, show 2 ^ (N + 1) * 2 = 2 ^ (N + 2) by ring]
    have hfrac_le : |(c (N + 1) : ℝ) ^ 2 - (c (N + 2) : ℝ)| / (c (N + 2) : ℝ) ≤
        (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) / (2 : ℝ) ^ (2 ^ (N + 1)) := by
      calc |(c (N + 1) : ℝ) ^ 2 - (c (N + 2) : ℝ)| / (c (N + 2) : ℝ)
          ≤ ((2 * (B : ℝ) + 2 * (B : ℝ) ^ 2) * (2 : ℝ) ^ (2 ^ (N + 1))) /
              ((2 : ℝ) ^ (2 ^ (N + 2)) / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hc2_lo
        _ = (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) / (2 : ℝ) ^ (2 ^ (N + 1)) := by
            rw [hsq]; field_simp; ring
    calc ((D N : ℝ) / (c (N + 1) : ℝ)) * (|(c (N + 1) : ℝ) ^ 2 - (c (N + 2) : ℝ)| / (c (N + 2) : ℝ))
        ≤ M * ((4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) / (2 : ℝ) ^ (2 ^ (N + 1))) :=
          mul_le_mul (hD_div_le N hN) hfrac_le (by positivity) (le_of_lt hM_pos)
      _ = M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) / (2 : ℝ) ^ (2 ^ (N + 1)) := by ring
  -- Choose `N ≥ N₁` so large that `|T (N + 1) - T N| < 1`, `|T (N + 2) - T (N + 1)| < 1`,
  -- and `(B + 1)^2 < 2^(2^(N + 1))`.
  set K : ℝ := 16 * M + M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) + ((B : ℝ) + 1) ^ 2 + 1
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt K
  set N : ℕ := max N₁ N₂
  have hN_ge1 : N₁ ≤ N := le_max_left _ _
  have hN_ge2 : N₂ ≤ N := le_max_right _ _
  have hK_lt_pow : ∀ m ≥ N, K < (2 : ℝ) ^ (2 ^ (m + 1)) := by
    intro m hm
    have hm1 : (N₂ : ℝ) < (2 : ℝ) ^ (2 ^ (m + 1)) := by
      have hlt : N₂ < 2 ^ (2 ^ (m + 1)) := by
        have h1 : N₂ ≤ m + 1 := by omega
        have h2 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        have h3 : 2 ^ (m + 1) < 2 ^ (2 ^ (m + 1)) := Nat.lt_two_pow_self
        omega
      exact_mod_cast hlt
    linarith
  have hT_eq_succ : ∀ m ≥ N, T (m + 1) = T m := by
    intro m hm
    have hm1 : N₁ ≤ m := le_trans hN_ge1 hm
    have he0 := htail_err m hm1
    have he1 := htail_err (m + 1) (by omega)
    have hms := hmain_step m hm1
    have hpow_mono : (2 : ℝ) ^ (2 ^ (m + 1)) ≤ (2 : ℝ) ^ (2 ^ (m + 2)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) (by omega))
    have he1_le : (T (m + 1) : ℝ) - (D (m + 1) : ℝ) / (c (m + 2) : ℝ) ≤
        8 * M / (2 : ℝ) ^ (2 ^ (m + 1)) :=
      le_trans he1.2 (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_mono)
    have hdiff_abs : |(T (m + 1) : ℝ) - (T m : ℝ)| < 1 := by
      have hdecomp : (T (m + 1) : ℝ) - (T m : ℝ) =
          ((T (m + 1) : ℝ) - (D (m + 1) : ℝ) / (c (m + 2) : ℝ)) -
          ((T m : ℝ) - (D m : ℝ) / (c (m + 1) : ℝ)) +
          ((D (m + 1) : ℝ) / (c (m + 2) : ℝ) - (D m : ℝ) / (c (m + 1) : ℝ)) := by ring
      have htri1 := abs_add_le
        (((T (m + 1) : ℝ) - (D (m + 1) : ℝ) / (c (m + 2) : ℝ)) -
         ((T m : ℝ) - (D m : ℝ) / (c (m + 1) : ℝ)))
        ((D (m + 1) : ℝ) / (c (m + 2) : ℝ) - (D m : ℝ) / (c (m + 1) : ℝ))
      have htri2 := abs_sub
        ((T (m + 1) : ℝ) - (D (m + 1) : ℝ) / (c (m + 2) : ℝ))
        ((T m : ℝ) - (D m : ℝ) / (c (m + 1) : ℝ))
      rw [abs_of_nonneg he1.1, abs_of_nonneg he0.1] at htri2
      have hsum_le : |(T (m + 1) : ℝ) - (T m : ℝ)| ≤
          (16 * M + M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2)) / (2 : ℝ) ^ (2 ^ (m + 1)) := by
        rw [hdecomp]
        have hadd : 8 * M / (2 : ℝ) ^ (2 ^ (m + 1)) + 8 * M / (2 : ℝ) ^ (2 ^ (m + 1)) +
            M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) / (2 : ℝ) ^ (2 ^ (m + 1)) =
            (16 * M + M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2)) / (2 : ℝ) ^ (2 ^ (m + 1)) := by ring
        linarith only [htri1, htri2, he0.2, he1_le, hms, hadd]
      have hK_lt := hK_lt_pow m hm
      have hnum_lt : 16 * M + M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) < (2 : ℝ) ^ (2 ^ (m + 1)) := by
        have hsq_nn : (0 : ℝ) ≤ ((B : ℝ) + 1) ^ 2 := by positivity
        dsimp [K] at hK_lt
        linarith only [hK_lt, hsq_nn]
      have hlt1 : (16 * M + M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2)) / (2 : ℝ) ^ (2 ^ (m + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr hnum_lt
      linarith only [hsum_le, hlt1]
    have hlt_int : |T (m + 1) - T m| < (1 : ℤ) := by exact_mod_cast hdiff_abs
    have hzero : T (m + 1) - T m = 0 := by
      rcases abs_lt.mp hlt_int with ⟨h1, h2⟩
      omega
    omega
  -- Sylvester-recurrence contradiction at `N`:
  have hTN1 : T (N + 1) = T N := hT_eq_succ N le_rfl
  have hTN2 : T (N + 2) = T (N + 1) := hT_eq_succ (N + 1) (by omega)
  have hrec1 : T (N + 1) = c (N + 1) * T N - D N := hT_rec N hN_ge1
  have hrec2 : T (N + 2) = c (N + 2) * T (N + 1) - D (N + 1) := hT_rec (N + 1) (by omega)
  have hD1 : D (N + 1) = c (N + 1) * D N := hD_succ N hN_ge1
  have hDN_eq : D N = (c (N + 1) - 1) * T N := by
    rw [hTN1] at hrec1
    linarith only [hrec1]
  have hDN1_eq : D (N + 1) = (c (N + 2) - 1) * T N := by
    rw [hTN2, hTN1] at hrec2
    linarith only [hrec2]
  have hmul_eq : (c (N + 2) - 1) * T N = (c (N + 1) * (c (N + 1) - 1)) * T N := by
    calc (c (N + 2) - 1) * T N = D (N + 1) := hDN1_eq.symm
      _ = c (N + 1) * D N := hD1
      _ = c (N + 1) * ((c (N + 1) - 1) * T N) := by rw [hDN_eq]
      _ = (c (N + 1) * (c (N + 1) - 1)) * T N := by ring
  have hTN_ne : T N ≠ 0 := ne_of_gt (hT_pos N hN_ge1)
  have hsylv : c (N + 2) - 1 = c (N + 1) * (c (N + 1) - 1) := mul_right_cancel₀ hTN_ne hmul_eq
  -- Expand `c (N + 1) = 2^(2^(N+1)) + b (N+1)` and `c (N + 2) = 2^(2^(N+2)) + b (N+2)`.
  have hpow_sq : (2 : ℤ) ^ (2 ^ (N + 2)) = ((2 : ℤ) ^ (2 ^ (N + 1))) ^ 2 := by
    rw [← pow_mul, show 2 ^ (N + 1) * 2 = 2 ^ (N + 2) by ring]
  have hodd_eq : (2 * b (N + 1) - 1) * (2 : ℤ) ^ (2 ^ (N + 1)) =
      b (N + 2) - b (N + 1) ^ 2 + b (N + 1) - 1 := by
    dsimp only [c] at hsylv
    rw [hpow_sq] at hsylv
    linarith only [hsylv]
  have hlhs_ge : (2 : ℤ) ^ (2 ^ (N + 1)) ≤ |(2 * b (N + 1) - 1) * (2 : ℤ) ^ (2 ^ (N + 1))| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (2 ^ (N + 1)))]
    have h1 := abs_two_mul_sub_one_ge_one (b (N + 1))
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ (2 ^ (N + 1)) := by positivity
    nlinarith only [h1, h2]
  have hrhs_le : |b (N + 2) - b (N + 1) ^ 2 + b (N + 1) - 1| ≤ ((B : ℤ) + 1) ^ 2 := by
    have hb1 := hb_bound (N + 1)
    have hb2 := hb_bound (N + 2)
    have h1 : -(B : ℤ) ≤ b (N + 1) ∧ b (N + 1) ≤ (B : ℤ) := abs_le.mp hb1
    have h2 : -(B : ℤ) ≤ b (N + 2) ∧ b (N + 2) ≤ (B : ℤ) := abs_le.mp hb2
    have hsq : b (N + 1) ^ 2 ≤ (B : ℤ) ^ 2 := by nlinarith only [h1.1, h1.2]
    have hsq0 : 0 ≤ b (N + 1) ^ 2 := sq_nonneg _
    rw [abs_le]
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hsq, hsq0]
  have hpow_le : (2 : ℤ) ^ (2 ^ (N + 1)) ≤ ((B : ℤ) + 1) ^ 2 := by
    rw [hodd_eq] at hlhs_ge
    exact le_trans hlhs_ge hrhs_le
  have hpow_le_real : (2 : ℝ) ^ (2 ^ (N + 1)) ≤ ((B : ℝ) + 1) ^ 2 := by
    have h := (Int.cast_le (R := ℝ)).mpr hpow_le
    push_cast at h
    exact h
  have hK_lt := hK_lt_pow N le_rfl
  have hM_nn : (0 : ℝ) ≤ 16 * M + M * (4 * (B : ℝ) + 4 * (B : ℝ) ^ 2) := by positivity
  dsimp [K] at hK_lt
  linarith only [hpow_le_real, hK_lt, hM_nn]

end Erdos264

