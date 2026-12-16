/-
Module 14: Complete Placeholder-Free Proofs of the Universal Bivariate Anti-Parity Obstruction
Kernel `W_anti(Omega_1, Omega_2) = 1 - (-1)^{Omega_1} * (-1)^{Omega_2}`, the Exact `U`-Rough
Composite-Kernel Decomposition Identity, and the Exact `omega = 4` Continuum Non-Negativity
Law `k_4(u1, u2, u3, u4) = max(0, min(2 * u1, 1 - 2 * u4)) >= 0`.
Corresponds to Paper 4 Theorem 1.2(3)(b), Paper 7 Theorem 1.4(iv) & (vi), and exp175.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GoldbachZfcReduction

open scoped BigOperators

/-! ### 1. Universal Bivariate Anti-Parity Obstruction Kernel (`Paper 4` & `Paper 7`, `exp175` Part 1) -/

/-- Bivariate Liouville anti-parity weight `W_anti(om1, om2) = 1 - (-1)^{om1} * (-1)^{om2}`
    acting on additive pairs `n1 + n2 = 2N` with `Omega(n1) = om1` and `Omega(n2) = om2`. -/
def bivariateAntiParityWeight (om1 om2 : Nat) : Int :=
  1 - (-1 : Int) ^ om1 * (-1 : Int) ^ om2

/-- Exact Parity Dichotomy of `W_anti` (`exp175` Part 1A):
    1. `W_anti(1, 1) = 0`: annihilates every Goldbach `1 + 1` prime pair;
    2. `W_anti(2 * r, 2 * s) = 0` and `W_anti(2 * r + 1, 2 * s + 1) = 0`: annihilates every
       same-parity restoring block (`2 + 2` collar semiprimes and `3 + 3` triprimes);
    3. `W_anti(2 * r + 2, 1) = 2` and `W_anti(2, 3) = 2`: assigns weight `2` to every terminal
       odd-depth Buchstab branch `(2r + 2) + 1` and every `(2, 3)` composite collision. -/
theorem bivariate_anti_parity_dichotomy (r s : Nat) :
    bivariateAntiParityWeight 1 1 = 0 ∧
    bivariateAntiParityWeight (2 * r) (2 * s) = 0 ∧
    bivariateAntiParityWeight (2 * r + 1) (2 * s + 1) = 0 ∧
    bivariateAntiParityWeight (2 * r + 2) 1 = 2 ∧
    bivariateAntiParityWeight 2 3 = 2 := by
  unfold bivariateAntiParityWeight
  have he1 : (-1 : Int) ^ (2 * r) = 1 := by
    rw [pow_mul]
    norm_num
  have he2 : (-1 : Int) ^ (2 * s) = 1 := by
    rw [pow_mul]
    norm_num
  have ho1 : (-1 : Int) ^ (2 * r + 1) = -1 := by
    rw [pow_add, he1]
    norm_num
  have ho2 : (-1 : Int) ^ (2 * s + 1) = -1 := by
    rw [pow_add, he2]
    norm_num
  have he_plus2 : (-1 : Int) ^ (2 * r + 2) = 1 := by
    rw [pow_add, he1]
    norm_num
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
  · rw [he1, he2]; norm_num
  · rw [ho1, ho2]; norm_num
  · rw [he_plus2]; norm_num

/-- Pointwise Non-Negativity and Factor-2 Ceiling of `W_anti`:
    For all `om1, om2 : Nat`, `0 <= W_anti(om1, om2) <= 2`. -/
theorem bivariate_anti_parity_bounds (om1 om2 : Nat) :
    0 ≤ bivariateAntiParityWeight om1 om2 ∧ bivariateAntiParityWeight om1 om2 ≤ 2 := by
  have hsign : ∀ n : Nat, (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
    intro n
    induction n with
    | zero => left; norm_num
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [h]
      · right; norm_num
      · left; norm_num
  unfold bivariateAntiParityWeight
  rcases hsign om1 with h1 | h1 <;>
    rcases hsign om2 with h2 | h2 <;>
    rw [h1, h2] <;> constructor <;> norm_num

/-! ### 2. Exact `U`-Rough Composite-Kernel Decomposition Identity (`Paper 7` Theorem 1.4(iv)(d)) -/

/-- Algebraic `U`-Rough Kernel Splitting Law (`exp175` Part 2A):
    When `P^-(m) > U` reduces `-mu_II^{(U, V)}(m)` to the proper-divisor Mobius sum
    `sumMid + sum d in I_gtY, mu d` (`sumMid = sum_{V < v <= Y_delta} mu(v)`), the kernel
    `-mu_II * log_m - sum_{d in I_gtY} mu(d) * log_d` equals
    `log_m * sumMid + sum_{d in I_gtY} mu(d) * (log_m - log_d)` identically. -/
theorem u_rough_kernel_split_identity {ι : Type*} [DecidableEq ι]
    (I_gtY : Finset ι) (muVal logD : ι → Real) (logM sumMid muII : Real)
    (h_muII : muII = -(sumMid + ∑ d ∈ I_gtY, muVal d)) :
    -muII * logM - (∑ d ∈ I_gtY, muVal d * logD d) =
      logM * sumMid + ∑ d ∈ I_gtY, muVal d * (logM - logD d) := by
  rw [h_muII]
  have hexp : ∑ d ∈ I_gtY, muVal d * (logM - logD d) =
      (∑ d ∈ I_gtY, muVal d) * logM - ∑ d ∈ I_gtY, muVal d * logD d := by
    have h1 : ∑ d ∈ I_gtY, muVal d * (logM - logD d) =
        ∑ d ∈ I_gtY, (muVal d * logM - muVal d * logD d) := by
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

/-! ### 3. Exact `omega = 4` Continuum Kernel Closed-Form and Non-Negativity Law (`exp175` Part 2B) -/

/-- Exact 14-subset continuum limit `k_4(u1, u2, u3, u4)` of `K_{U, V}(q1 q2 q3 q4) / log X`
    as `(alpha_U, delta) -> (0^+, 0^+)`, written via complement subsets `T = [4] \ S` with `u_T < 1/2`. -/
noncomputable def omega4ContinuumKernel (u1 u2 u3 u4 : Real) : Real :=
  (if u1 < 1 / 2 then -u1 else 0) +
  (if u2 < 1 / 2 then -u2 else 0) +
  (if u3 < 1 / 2 then -u3 else 0) +
  (if u4 < 1 / 2 then -u4 else 0) +
  (if u1 + u2 < 1 / 2 then u1 + u2 else 0) +
  (if u1 + u3 < 1 / 2 then u1 + u3 else 0) +
  (if u1 + u4 < 1 / 2 then u1 + u4 else 0) +
  (if u2 + u3 < 1 / 2 then u2 + u3 else 0) +
  (if u2 + u4 < 1 / 2 then u2 + u4 else 0) +
  (if u3 + u4 < 1 / 2 then u3 + u4 else 0) +
  (if u1 + u2 + u3 < 1 / 2 then -(u1 + u2 + u3) else 0) +
  (if u1 + u2 + u4 < 1 / 2 then -(u1 + u2 + u4) else 0) +
  (if u1 + u3 + u4 < 1 / 2 then -(u1 + u3 + u4) else 0) +
  (if u2 + u3 + u4 < 1 / 2 then -(u2 + u3 + u4) else 0)

/-- Exact Closed-Form and Pointwise Non-Negativity Theorem on the `omega = 4` Simplex
    (`Paper 7` Theorem 1.4(iv)(d), `exp175` Part 2B):
    For any ordered positive 4-prime exponents `0 < u1 < u2 < u3 < u4` with `u1 + u2 + u3 + u4 = 1`
    outside the measure-zero tie hyperplanes `u1 + u4 = 1/2` and `u4 = 1/2`,
    `omega4ContinuumKernel u1 u2 u3 u4 = max 0 (min (2 * u1) (1 - 2 * u4)) >= 0`.
    Consequently `M_4^-(0^+, 0^+) = 0` identically, and the second negative parity layer of
    `K_{U, V}` shifts up to `omega = 5`. -/
theorem omega4_continuum_kernel_closed_form_and_nonneg {u1 u2 u3 u4 : Real}
    (hu1 : 0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4)
    (hsum : u1 + u2 + u3 + u4 = 1)
    (h_no_tie14 : u1 + u4 ≠ 1 / 2)
    (h_no_tie4 : u4 ≠ 1 / 2) :
    omega4ContinuumKernel u1 u2 u3 u4 = max 0 (min (2 * u1) (1 - 2 * u4)) ∧
      0 ≤ omega4ContinuumKernel u1 u2 u3 u4 := by
  have h_u1_half : u1 < 1 / 2 := by linarith
  have h_u2_half : u2 < 1 / 2 := by linarith
  have h_u3_half : u3 < 1 / 2 := by linarith
  have h_12_half : u1 + u2 < 1 / 2 := by linarith
  have h_13_half : u1 + u3 < 1 / 2 := by linarith
  have h_24_gt : ¬ (u2 + u4 < 1 / 2) := by linarith
  have h_34_gt : ¬ (u3 + u4 < 1 / 2) := by linarith
  have h_124_gt : ¬ (u1 + u2 + u4 < 1 / 2) := by linarith
  have h_134_gt : ¬ (u1 + u3 + u4 < 1 / 2) := by linarith
  have h_234_gt : ¬ (u2 + u3 + u4 < 1 / 2) := by linarith
  have heq : omega4ContinuumKernel u1 u2 u3 u4 = max 0 (min (2 * u1) (1 - 2 * u4)) := by
    unfold omega4ContinuumKernel
    rw [if_pos h_u1_half, if_pos h_u2_half, if_pos h_u3_half,
        if_pos h_12_half, if_pos h_13_half,
        if_neg h_24_gt, if_neg h_34_gt,
        if_neg h_124_gt, if_neg h_134_gt, if_neg h_234_gt]
    rcases lt_or_gt_of_ne h_no_tie14 with h14_lt | h14_gt
    · -- Case I: `u1 + u4 < 1/2` (`u4 < 1/2`, `u2 + u3 > 1/2`, `u1 + u2 + u3 > 1/2`, `2 * u1 < 1 - 2 * u4`)
      have hu4_lt : u4 < 1 / 2 := by linarith
      have h23_gt : ¬ (u2 + u3 < 1 / 2) := by linarith
      have h123_gt : ¬ (u1 + u2 + u3 < 1 / 2) := by linarith
      rw [if_pos hu4_lt, if_pos h14_lt, if_neg h23_gt, if_neg h123_gt]
      have hmin : min (2 * u1) (1 - 2 * u4) = 2 * u1 := min_eq_left (by linarith)
      have hmax : max 0 (2 * u1) = 2 * u1 := max_eq_right (by linarith)
      rw [hmin, hmax]
      linarith
    · -- Case II: `u1 + u4 > 1/2` (`u2 + u3 < 1/2`)
      have h14_neg : ¬ (u1 + u4 < 1 / 2) := by linarith
      have h23_lt : u2 + u3 < 1 / 2 := by linarith
      rw [if_neg h14_neg, if_pos h23_lt]
      rcases lt_or_gt_of_ne h_no_tie4 with hu4_lt | hu4_gt
      · -- Subcase IIa: `u4 < 1/2` (`u1 + u2 + u3 > 1/2`, `0 < 1 - 2 * u4 < 2 * u1`)
        have h123_gt : ¬ (u1 + u2 + u3 < 1 / 2) := by linarith
        rw [if_pos hu4_lt, if_neg h123_gt]
        have hmin : min (2 * u1) (1 - 2 * u4) = 1 - 2 * u4 := min_eq_right (by linarith)
        have hmax : max 0 (1 - 2 * u4) = 1 - 2 * u4 := max_eq_right (by linarith)
        rw [hmin, hmax]
        linarith
      · -- Subcase IIb: `u4 > 1/2` (Universal Zero Cone: `u1 + u2 + u3 < 1/2`, kernel = 0)
        have hu4_neg : ¬ (u4 < 1 / 2) := by linarith
        have h123_lt : u1 + u2 + u3 < 1 / 2 := by linarith
        rw [if_neg hu4_neg, if_pos h123_lt]
        have hmin : min (2 * u1) (1 - 2 * u4) = 1 - 2 * u4 := min_eq_right (by linarith)
        have hmax : max 0 (1 - 2 * u4) = 0 := max_eq_left (by linarith)
        rw [hmin, hmax]
        linarith
  exact ⟨heq, by rw [heq]; exact le_max_left 0 _⟩

end GoldbachZfcReduction
