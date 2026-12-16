/-
Module 12: Complete Placeholder-Free Proofs of the Shifted Double-Small-Prime Linear Selberg
Pre-Sieve Annihilation Identity, the Bandlimited Fejer--AM-GM Short-Interval Window Transfer
Inequality, and the Universal Balanced-Free Omega = 3 & Omega = 4 Simplex Subdomain Covering
Theorems Inside the Bombieri--Friedlander--Iwaniec [1/7, 3/7] Well-Factorable Window.
Corresponds to Paper 4 Theorem 1.2(3)(b), Paper 7 Theorems 1.4(vii) & 1.5(i), and exp172--exp173.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace GoldbachZfcReduction

open scoped BigOperators

/-! ### 1. Double-Small-Prime Linear Selberg Pre-Sieve Annihilation (`Paper 7` Theorem 1.4(vii)) -/

/-- Normalized linear Selberg pre-sieve polynomial `P_{beta0}(u) = 1 - u / beta0`. -/
noncomputable def linearSelbergPoly (beta0 u : Real) : Real :=
  1 - u / beta0

/-- Shifted Four-Subset Alternating Sum Identity (`exp172` Part 1B):
    For any nonzero cutoff `beta0` and any logarithmic prime exponents `u0, u1, u2`,
    `P(u0) - P(u0 + u1) - P(u0 + u2) + P(u0 + u1 + u2) = 0` identically. -/
theorem linear_selberg_four_subset_shifted_zero (beta0 u0 u1 u2 : Real)
    (hb : beta0 ≠ 0) :
    linearSelbergPoly beta0 u0
      - linearSelbergPoly beta0 (u0 + u1)
      - linearSelbergPoly beta0 (u0 + u2)
      + linearSelbergPoly beta0 (u0 + u1 + u2) = 0 := by
  unfold linearSelbergPoly
  field_simp [hb]
  ring

/-- Specializing to `u0 = 0` (`q1 * q2 <= U0` with no other primes `<= U0`), the squared
    Selberg pre-sieve weight `W_P^+(q1 * q2 * m'')` vanishes identically (`Paper 7` Theorem 1.4(vii)). -/
theorem double_small_prime_presieve_sq_zero (beta0 u1 u2 : Real)
    (hb : beta0 ≠ 0) :
    (1 - linearSelbergPoly beta0 u1
       - linearSelbergPoly beta0 u2
       + linearSelbergPoly beta0 (u1 + u2)) ^ 2 = 0 := by
  have h0 : linearSelbergPoly beta0 0 = 1 := by
    unfold linearSelbergPoly
    simp
  have hsum := linear_selberg_four_subset_shifted_zero beta0 0 u1 u2 hb
  rw [h0] at hsum
  simp only [zero_add] at hsum
  rw [hsum]
  ring

/-! ### 2. Bandlimited Fejer--AM-GM Short-Interval Window Transfer (`Paper 7` Theorem 1.5(i)) -/

/-- Exact Symmetric Fejer--AM-GM Window Transfer Bound (`exp173` Part 1A):
    For any symmetric nonnegative bandlimited kernel `W x y = W y x >= 0` on a finite grid `I`
    and any real amplitudes `A, B : ι -> Real`,
    `sum_{x, y in I} (A x * B x * A y * B y) * W x y <= sum_{x in I} (A x)^2 * (sum_{y in I} (B y)^2 * W x y)`. -/
theorem fejer_amgm_window_transfer_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A B : ι → Real) (W : ι → ι → Real)
    (hW_nonneg : ∀ x ∈ I, ∀ y ∈ I, 0 ≤ W x y)
    (hW_symm : ∀ x ∈ I, ∀ y ∈ I, W x y = W y x) :
    (∑ x ∈ I, ∑ y ∈ I, (A x * B x * A y * B y) * W x y) ≤
      ∑ x ∈ I, (A x) ^ 2 * (∑ y ∈ I, (B y) ^ 2 * W x y) := by
  have hdiff : (0 : Real) ≤ ∑ x ∈ I, ∑ y ∈ I, (A x * B y - A y * B x) ^ 2 * W x y :=
    Finset.sum_nonneg (fun x hx => Finset.sum_nonneg (fun y hy =>
      mul_nonneg (sq_nonneg (A x * B y - A y * B x)) (hW_nonneg x hx y hy)))
  have hexp : ∑ x ∈ I, ∑ y ∈ I, (A x * B y - A y * B x) ^ 2 * W x y =
      (∑ x ∈ I, ∑ y ∈ I, ((A x) ^ 2 * (B y) ^ 2) * W x y) +
      (∑ x ∈ I, ∑ y ∈ I, ((A y) ^ 2 * (B x) ^ 2) * W x y) -
      2 * (∑ x ∈ I, ∑ y ∈ I, (A x * B x * A y * B y) * W x y) := by
    have h1 : ∑ x ∈ I, ∑ y ∈ I, (A x * B y - A y * B x) ^ 2 * W x y =
        ∑ x ∈ I, ∑ y ∈ I,
          ((((A x) ^ 2 * (B y) ^ 2) * W x y + ((A y) ^ 2 * (B x) ^ 2) * W x y) -
            (2 * ((A x * B x * A y * B y) * W x y))) := by
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _; ring
    rw [h1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : ∑ x ∈ I, ∑ y ∈ I, ((A y) ^ 2 * (B x) ^ 2) * W x y =
      ∑ x ∈ I, ∑ y ∈ I, ((A x) ^ 2 * (B y) ^ 2) * W x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y hy
    apply Finset.sum_congr rfl; intro x hx
    rw [hW_symm x hx y hy]
  have hfactor : ∑ x ∈ I, (A x) ^ 2 * (∑ y ∈ I, (B y) ^ 2 * W x y) =
      ∑ x ∈ I, ∑ y ∈ I, ((A x) ^ 2 * (B y) ^ 2) * W x y := by
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; ring
  linarith

/-- Uniform Short-Arc Supremum Corollary (`Paper 7` eq. (1.13), `exp173` Part 1A):
    If every local `B`-window satisfies `sum_{y in I} (B y)^2 * W x y <= M_B`, then the double
    correlation sum is bounded by `(sum_{x in I} (A x)^2) * M_B`, eliminating the `X_0^2` floor. -/
theorem fejer_amgm_sup_window_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A B : ι → Real) (W : ι → ι → Real) (MB : Real)
    (hW_nonneg : ∀ x ∈ I, ∀ y ∈ I, 0 ≤ W x y)
    (hW_symm : ∀ x ∈ I, ∀ y ∈ I, W x y = W y x)
    (hMB : ∀ x ∈ I, (∑ y ∈ I, (B y) ^ 2 * W x y) ≤ MB) :
    (∑ x ∈ I, ∑ y ∈ I, (A x * B x * A y * B y) * W x y) ≤
      (∑ x ∈ I, (A x) ^ 2) * MB := by
  have h1 := fejer_amgm_window_transfer_bound I A B W hW_nonneg hW_symm
  have h2 : (∑ x ∈ I, (A x) ^ 2 * (∑ y ∈ I, (B y) ^ 2 * W x y)) ≤
      ∑ x ∈ I, (A x) ^ 2 * MB := by
    apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_left (hMB x hx) (sq_nonneg (A x))
  rw [← Finset.sum_mul] at h2
  exact le_trans h1 h2

/-! ### 3. Universal Balanced-Free `Omega = 3` & `Omega = 4` Simplex Subdomain Covers (`Paper 4`) -/

/-- Universal Balanced-Free `Omega = 3` Three-Subdomain Covering Theorem (`Paper 4` Theorem 1.2(3)(b)):
    For every `eta in (0, 1/3]` and every `(u1, u2, u3)` on the `3`-prime simplex
    `eta <= u1 <= u2 <= u3`, `u1 + u2 + u3 = 1`, one of the three factors `u3`, `u2`, or `u1 + u2`
    lies strictly below `(1 - eta) / 2 < 1 / 2`:
    - Balanced subdomain (`u3 <= (1 - eta)/2`): `u3 in [1/3, (1 - eta)/2]`;
    - Collar-straddling subdomain (`(1 - eta)/2 < u3 < (1 + eta)/2`): `u2 in [eta, (1 - eta)/2)`
      and `u2 > (1 - eta)/4`;
    - Skew subdomain (`u3 >= (1 + eta)/2`): `u1 + u2 in [2 * eta, (1 - eta)/2]`. -/
theorem omega3_universal_balanced_free_cover {eta u1 u2 u3 : Real}
    (_heta_pos : 0 < eta) (_heta_hi : eta ≤ 1 / 3)
    (hu1 : eta ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3)
    (hsum : u1 + u2 + u3 = 1) :
    (1 / 3 ≤ u3 ∧ u3 ≤ (1 - eta) / 2) ∨
    (eta ≤ u2 ∧ (1 - eta) / 4 < u2 ∧ u2 < (1 - eta) / 2) ∨
    (2 * eta ≤ u1 + u2 ∧ u1 + u2 ≤ (1 - eta) / 2) := by
  by_cases hbal : u3 ≤ (1 - eta) / 2
  · left
    exact ⟨by linarith, hbal⟩
  · right
    by_cases hmid : u3 < (1 + eta) / 2
    · left
      refine ⟨by linarith, by linarith, by linarith⟩
    · right
      exact ⟨by linarith, by linarith⟩

/-- Full Containment of `Delta_3(eta)` Inside `[5/24, 5/12] subset (1/7, 3/7)` for All `eta in [1/6, 1/3]`
    (`Paper 4` Theorem 1.2(3)(b), `exp173` Part 2A):
    Every `3`-prime with `P^-(n_1) >= (2N)^{1/6}` admits a bilinear factor exponent strictly inside
    Bombieri--Friedlander--Iwaniec's well-factorable window `(1/7, 3/7)`. -/
theorem omega3_ge_one_sixth_inside_bfi_window {eta u1 u2 u3 : Real}
    (heta_lo : 1 / 6 ≤ eta) (heta_hi : eta ≤ 1 / 3)
    (hu1 : eta ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3)
    (hsum : u1 + u2 + u3 = 1) :
    (1 / 7 < u3 ∧ u3 < 3 / 7) ∨
    (1 / 7 < u2 ∧ u2 < 3 / 7) ∨
    (1 / 7 < u1 + u2 ∧ u1 + u2 < 3 / 7) := by
  have hcov := omega3_universal_balanced_free_cover
    (by linarith : 0 < eta) heta_hi hu1 hu12 hu23 hsum
  rcases hcov with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · left; exact ⟨by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith⟩
  · right; right; exact ⟨by linarith, by linarith⟩

/-- At `eta = 1 / 4`, the skew subdomain vanishes completely and every `3`-prime has a
    **single prime** factor (`u2` or `u3`) in `[1/4, 3/8] subset (1/7, 3/7)` (`exp173` Part 2A). -/
theorem omega3_one_fourth_single_prime_cover {u1 u2 u3 : Real}
    (hu1 : 1 / 4 ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3)
    (hsum : u1 + u2 + u3 = 1) :
    (1 / 4 ≤ u3 ∧ u3 ≤ 3 / 8) ∨ (1 / 4 ≤ u2 ∧ u2 < 3 / 8) := by
  by_cases h : u3 ≤ 3 / 8
  · left; exact ⟨by linarith, h⟩
  · right; exact ⟨by linarith, by linarith⟩

/-- For every `eta in [1/5, 1/4]`, `100%` of the `Omega = 4` simplex `Delta_4(eta)` has its
    largest single prime factor `u4` inside `[1/4, 2/5] subset (1/7, 3/7)` (`exp173` Part 2A). -/
theorem omega4_ge_one_fifth_inside_bfi_window {eta u1 u2 u3 u4 : Real}
    (heta : 1 / 5 ≤ eta)
    (hu1 : eta ≤ u1) (hu12 : u1 ≤ u2) (hu23 : u2 ≤ u3) (hu34 : u3 ≤ u4)
    (hsum : u1 + u2 + u3 + u4 = 1) :
    1 / 4 ≤ u4 ∧ u4 ≤ 2 / 5 ∧ 1 / 7 < u4 ∧ u4 < 3 / 7 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end GoldbachZfcReduction
