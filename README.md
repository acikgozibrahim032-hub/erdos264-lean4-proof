# Erdős Problem #264 (`erdos_264.variants.example`) — Lean 4 Formal Proof

Kernel-checked Lean 4 / Mathlib formalization of Erdős's (1975) theorem that $a_n = 2^{2^n}$ is an irrationality sequence, matching `Erdos264.erdos_264.variants.example` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/264.lean) verbatim:

```lean
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

theorem erdos_264.variants.example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n))
```

## Verification Standard
- **Toolchain:** `leanprover/lean4:v4.33.1` / `mathlib4` `rev = "v4.33.1"` (matching `google-deepmind/formal-conjectures`)
- **Integrity:** `0 sorry`, `0 admit`, `0 native_decide`, no monolith `import Mathlib`, `0` warnings
- **Axioms:** strictly `[propext, Classical.choice, Quot.sound]`

## Proof Overview (`Erdos264/VariantsExample.lean`)
1. Assume for contradiction that $\sum_{n=0}^{\infty} \frac{1}{c_n} = \frac{p}{q} \in \mathbb{Q}$ ($q > 0$, $c_n = 2^{2^n} + b_n$, $|b_n| \le B$).
2. Define $D_N := q \prod_{k=0}^{N} |c_k| \in \mathbb{Z}_{>0}$ and the integer scaled tail $T_N := D_N \sum_{k=0}^{\infty} \frac{1}{c_{N+1+k}} \in \mathbb{Z}_{>0}$ ($N \ge N_1$), satisfying $T_{N+1} = c_{N+1} T_N - D_N$.
3. Prove $D_N / c_{N+1} \le M$ uniformly via the elementary induction $\prod_{j=0}^{m-1} (1 + 2^{-(j+2)}) \le 4 - 2 / 2^m$ (no `log`, `exp`, or infinite products).
4. Bound $|T_{N+1} - T_N| = O((M + M B^2) / 2^{2^{N+1}}) < 1$ for sufficiently large $N$, forcing $T_{N+1} = T_N = T_{N+2} > 0$.
5. Deduce Sylvester's recurrence $c_{N+2} - 1 = c_{N+1}(c_{N+1} - 1)$, which simplifies to
   $$(2 b_{N+1} - 1) \cdot 2^{2^{N+1}} = b_{N+2} - b_{N+1}^2 + b_{N+1} - 1.$$
   Since $2 b_{N+1} - 1$ is odd ($|2 b_{N+1} - 1| \ge 1$), this forces $2^{2^{N+1}} \le (B + 1)^2$, contradiction.

## Local Build
```bash
lake exe cache get && lake build
```

## Author
İbrahim Açıkgöz ([`acikgozibrahim032-hub`](https://github.com/acikgozibrahim032-hub))
