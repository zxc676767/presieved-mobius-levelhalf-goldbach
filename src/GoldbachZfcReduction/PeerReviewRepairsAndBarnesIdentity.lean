/-
Module 24: De-Opaqued Hardy-Littlewood Scale Positivity, Universal Unrestricted Finite-Field First
Barnes Lemma (`Paper 5` Theorem 1.1), Repaired `2x2` Collision Rectangle & Rank-1 Shifted Fourth
Trace Identities (`Paper 5` Theorem 1.2(1), `Paper 6` Theorem 1.2(1), `Paper 1` Theorem 1.5(2)),
and Opposite-Sign Triprime & Real-Cutoff Dichotomies (`Paper 7` Theorems 1.1 & 1.4)
Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders, zero `opaque`, and zero `native_decide`:
  1. De-opaqued Hardy-Littlewood scale positivity:
       `twinPrimeConstC2_pos`, `oddPrimeFactorRatioProd_ge_one`, `goldbachSingularSeries_ge_two_C2`,
       and `hlPrimeScale_pos` (`0 < hlPrimeScale twoN` unconditionally for all `twoN ≥ 2`).
  2. Universal Unrestricted Finite-Field First Barnes Lemma (`Paper 5` Theorem 1.1(1) & 1.1(3)):
       `ff_barnes_2F1_hypergeometric_reduction` and `ff_first_barnes_universal_identity` over any
       finite field `F` (`[Field F] [Fintype F]`) and target field `K` (`[Field K]`), covering all
       degenerate trivial-character boundary cases without exception.
  3. Repaired `2x2` Type-II Collision Rectangle (`Paper 5` Theorem 1.2(1)):
       `collision_rectangle_identity`, `collision_rectangle_strict_ordering`,
       `collision_rectangle_automatic_coprimality`, and `rectangle_witness_22`.
  4. Exact Rank-1 Shifted Fourth-Trace Identity with Cubic Cross Term (`Paper 6` Theorem 1.2(1))
     & Dyadic-Triadic Geometric Sum (`Paper 1` line 517):
       `rank1_shifted_fourth_trace_exact_identity`, `fourth_trace_counterexample_15_div_28`,
       and `dyadic_triadic_geometric_sum_identity`.
  5. Real-Cutoff `⌊Y⌋ + 1` Equivalence & Opposite-Sign Triprime Laws (`Paper 7` Sections 7.1-7.4):
       `real_cutoff_lt_nat_iff_floor_add_one_le`, `K_UV_super_Y_triprime_neg` (`-log(q1*q2*q3) < 0`
       on `Y < q1 < q2 < q3`), `K_UV_sub_V_super_Y_triprime_pos` (`+log(q1*q2*q3) > 0` on
       `U < q1 < q2 < q3 ≤ V` with `Y < q1*q2`), and concrete boundary regression witnesses.
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GoldbachZfcReduction.AnalyticAxioms
import GoldbachZfcReduction.MainReduction
import GoldbachZfcReduction.NumericalCertAndHybridGramPhase
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert
import GoldbachZfcReduction.TopShellFareyGapDichotomyAndBoundaryCalculus

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Part 1: De-Opaqued Hardy-Littlewood Singular Series & `hlPrimeScale` Positivity -/

theorem twinPrimeConstC2_pos : (0 : Real) < twinPrimeConstC2 :=
  Real.exp_pos _

theorem oddPrimeFactorRatioProd_ge_one (twoN : Nat) :
    (1 : Real) ≤ oddPrimeFactorRatioProd twoN := by
  unfold oddPrimeFactorRatioProd
  have hterm : ∀ p ∈ twoN.divisors.filter (fun p => Nat.Prime p ∧ 2 < p),
      (1 : Real) ≤ ((p : Real) - 1) / ((p : Real) - 2) := by
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2
    have hpR : (3 : Real) ≤ (p : Real) := by exact_mod_cast (by omega : 3 ≤ p)
    have hden : (0 : Real) < (p : Real) - 2 := by linarith
    rw [one_le_div hden]
    linarith
  suffices hgen : ∀ (S : Finset Nat),
      (∀ p ∈ S, (1 : Real) ≤ ((p : Real) - 1) / ((p : Real) - 2)) →
      (1 : Real) ≤ ∏ p ∈ S, ((p : Real) - 1) / ((p : Real) - 2) from
    hgen _ hterm
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hall
    rw [Finset.prod_insert ha]
    have h1 : (1 : Real) ≤ ((a : Real) - 1) / ((a : Real) - 2) :=
      hall a (Finset.mem_insert_self a s)
    have h2 : (1 : Real) ≤ ∏ p ∈ s, ((p : Real) - 1) / ((p : Real) - 2) :=
      ih (fun p hp => hall p (Finset.mem_insert_of_mem hp))
    nlinarith

theorem goldbachSingularSeries_ge_two_C2 (twoN : Nat) :
    2 * twinPrimeConstC2 ≤ goldbachSingularSeries twoN := by
  unfold goldbachSingularSeries
  have h1 := oddPrimeFactorRatioProd_ge_one twoN
  have h2 : (0 : Real) ≤ 2 * twinPrimeConstC2 := by
    have := twinPrimeConstC2_pos
    linarith
  nlinarith

/-- Unconditional kernel positivity of the concrete Hardy-Littlewood scale `hlPrimeScale twoN`
    for every `twoN ≥ 2` (discharging `hl_pos` without opaque axioms). -/
theorem hlPrimeScale_pos {twoN : Nat} (hN : 2 ≤ twoN) :
    (0 : Real) < hlPrimeScale twoN := by
  unfold hlPrimeScale
  have hC2 : (0 : Real) < 2 * twinPrimeConstC2 := by
    have := twinPrimeConstC2_pos
    linarith
  have hS : (0 : Real) < goldbachSingularSeries twoN :=
    lt_of_lt_of_le hC2 (goldbachSingularSeries_ge_two_C2 twoN)
  have hNR : (1 : Real) < (twoN : Real) := by exact_mod_cast (by omega : 1 < twoN)
  have hNpos : (0 : Real) < (twoN : Real) := by linarith
  have hlog : (0 : Real) < Real.log (twoN : Real) := Real.log_pos hNR
  exact div_pos (mul_pos hS hNpos) (sq_pos_of_pos hlog)

/-! ### Part 2: Universal Unrestricted Finite-Field First Barnes Lemma (`Paper 5` Theorem 1.1) -/

/-- Inverse (conjugate) multiplicative character `χ⁻¹(x) := χ(x⁻¹)` on `Fˣ`. -/
def ffCharInv {F K : Type*} [Field F] [Field K] (χ : Fˣ →* K) : Fˣ →* K where
  toFun x := χ x⁻¹
  map_one' := by simp
  map_mul' x y := by
    dsimp only
    have hxy : (x * y)⁻¹ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    rw [hxy, map_mul, mul_comm]

lemma ffCharInv_apply {F K : Type*} [Field F] [Field K] (χ : Fˣ →* K) (x : Fˣ) :
    ffCharInv χ x = χ x⁻¹ := rfl

lemma mul_ffCharInv_self {F K : Type*} [Field F] [Field K] (χ : Fˣ →* K) :
    χ * ffCharInv χ = 1 := by
  ext x
  change χ x * χ x⁻¹ = 1
  have hx : x * x⁻¹ = 1 := by group
  rw [← map_mul, hx, map_one]

/-- Extension of `χ : Fˣ →* K` by zero to all of `F`. -/
def ffEvalChar {F K : Type*} [Field F] [DecidableEq F] [Field K] (χ : Fˣ →* K) (a : F) : K :=
  if ha : a = 0 then 0 else χ (Units.mk0 a ha)

lemma ffEvalChar_unit {F K : Type*} [Field F] [DecidableEq F] [Field K] (χ : Fˣ →* K) (u : Fˣ) :
    ffEvalChar χ (u : F) = χ u := by
  unfold ffEvalChar
  rw [dif_neg u.ne_zero]
  congr 1
  ext
  rfl

/-- Finite-field Gauss sum `τ_ψ(χ) = ∑_{x ∈ Fˣ} χ(x) ψ(x)`. -/
def ffGaussSum {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (ψ : F → K) (χ : Fˣ →* K) : K :=
  ∑ x : Fˣ, χ x * ψ (x : F)

/-- Shifted Gauss sum `G_ψ(χ, w) = ∑_{x ∈ Fˣ} χ(x) ψ(w x)`. -/
def ffShiftedGauss {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (ψ : F → K) (χ : Fˣ →* K) (w : F) : K :=
  ∑ x : Fˣ, χ x * ψ (w * (x : F))

/-- Finite-field Jacobi sum `J(χ₁, χ₂) = ∑_{v ∈ F \ {0, 1}} χ₁(v) χ₂(1 - v)`. -/
def ffJacobiSum {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (χ₁ χ₂ : Fˣ →* K) : K :=
  ∑ v ∈ (Finset.univ : Finset F).filter (fun v => v ≠ 0 ∧ v ≠ 1),
    ffEvalChar χ₁ v * ffEvalChar χ₂ (1 - v)

/-- Unconditional character orthogonality over `Fˣ`: `∑_{z ∈ Fˣ} η(z)` equals `|Fˣ|` if `η = 1`
    and `0` otherwise. -/
theorem sum_units_char_eq_ite {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (η : Fˣ →* K) :
    (∑ z : Fˣ, η z) = (open Classical in if η = 1 then (Fintype.card Fˣ : K) else 0) := by
  classical
  by_cases h : η = 1
  · rw [if_pos h, h]
    simp
  · rw [if_neg h]
    have hex : ∃ z₀ : Fˣ, η z₀ ≠ 1 := by
      by_contra hall
      push_neg at hall
      apply h
      ext z
      exact hall z
    rcases hex with ⟨z₀, hz₀⟩
    have hshift : (∑ z : Fˣ, η z) = η z₀ * (∑ z : Fˣ, η z) := by
      calc (∑ z : Fˣ, η z)
          = ∑ z : Fˣ, η (z₀ * z) := by
              symm
              exact Fintype.sum_equiv (Equiv.mulLeft z₀) _ _ (fun _ => rfl)
        _ = ∑ z : Fˣ, η z₀ * η z := by
              apply Finset.sum_congr rfl
              intro z _; exact map_mul η z₀ z
        _ = η z₀ * (∑ z : Fˣ, η z) := by rw [← Finset.mul_sum]
    have hzero : (η z₀ - 1) * (∑ z : Fˣ, η z) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exfalso; exact hz₀ (sub_eq_zero.mp h1)
    · exact h2

lemma ffShiftedGauss_zero {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ0 : ψ 0 = 1) (η : Fˣ →* K) :
    ffShiftedGauss ψ η 0 = (open Classical in if η = 1 then (Fintype.card Fˣ : K) else 0) := by
  unfold ffShiftedGauss
  simp only [zero_mul, hψ0, mul_one]
  exact sum_units_char_eq_ite η

lemma ffShiftedGauss_ne_zero {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (ψ : F → K) (η : Fˣ →* K) {w : F} (hw : w ≠ 0) :
    ffShiftedGauss ψ η w = ffEvalChar (ffCharInv η) w * ffGaussSum ψ η := by
  let wu : Fˣ := Units.mk0 w hw
  have hwu_val : (wu : F) = w := rfl
  unfold ffShiftedGauss ffGaussSum
  calc (∑ x : Fˣ, η x * ψ (w * (x : F)))
      = ∑ z : Fˣ, η (wu⁻¹ * z) * ψ (w * ((wu⁻¹ * z : Fˣ) : F)) := by
          symm
          exact Fintype.sum_equiv (Equiv.mulLeft wu⁻¹) _ _ (fun _ => rfl)
    _ = ∑ z : Fˣ, (η wu⁻¹) * (η z * ψ (z : F)) := by
          apply Finset.sum_congr rfl
          intro z _
          have hwz : w * ((wu⁻¹ * z : Fˣ) : F) = (z : F) := by
            rw [Units.val_mul, ← hwu_val, ← mul_assoc, Units.mul_inv, one_mul]
          rw [map_mul, hwz, mul_assoc]
    _ = (η wu⁻¹) * (∑ z : Fˣ, η z * ψ (z : F)) := by rw [← Finset.mul_sum]
    _ = ffEvalChar (ffCharInv η) w * (∑ z : Fˣ, η z * ψ (z : F)) := by
          congr 1
          unfold ffEvalChar
          rw [dif_neg hw]
          rfl

/-- Finite-Field `${}_2 F_1(t)` Hypergeometric Reduction (`Paper 5` Theorem 1.1(3), eq. `(127)`):
    Over any finite field `F` with dual character group `X_F`, the four-fold Gauss-sum character
    transform reduces identically to the single-variable `${}_2 F_1(t)` sum. -/
theorem ff_barnes_2F1_hypergeometric_reduction
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (ψ : F → K) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (X_F : Finset (Fˣ →* K))
    (horth : ∀ g : Fˣ, (∑ χ ∈ X_F, χ g) =
      if g = 1 then (Fintype.card Fˣ : K) else 0)
    (hcard : (Fintype.card Fˣ : K) ≠ 0)
    (A1 A2 B1 B2 : Fˣ →* K) (t : Fˣ) :
    (Fintype.card Fˣ : K)⁻¹ *
      (∑ χ ∈ X_F,
        ffGaussSum ψ (A1 * χ) * ffGaussSum ψ (A2 * χ) *
        ffGaussSum ψ (B1 * ffCharInv χ) * ffGaussSum ψ (B2 * ffCharInv χ) * χ t) =
    B2 t * ∑ u : Fˣ,
      (A1 * B2) u *
      ffShiftedGauss ψ (A1 * B1) ((u : F) + 1) *
      ffShiftedGauss ψ (A2 * B2) ((t : F) * (u : F) + 1) := by
  let C : K := (Fintype.card Fˣ : K)
  have hsum_chi :
      (∑ χ ∈ X_F,
        ffGaussSum ψ (A1 * χ) * ffGaussSum ψ (A2 * χ) *
        ffGaussSum ψ (B1 * ffCharInv χ) * ffGaussSum ψ (B2 * ffCharInv χ) * χ t) =
      ∑ x1 : Fˣ, ∑ x2 : Fˣ, ∑ y1 : Fˣ, ∑ y2 : Fˣ,
        A1 x1 * A2 x2 * B1 y1 * B2 y2 *
        ψ ((x1 : F) + (x2 : F) + (y1 : F) + (y2 : F)) *
        (∑ χ ∈ X_F, χ (t * x1 * x2 * y1⁻¹ * y2⁻¹)) := by
    unfold ffGaussSum
    trans (∑ χ ∈ X_F, ∑ x1 : Fˣ, ∑ x2 : Fˣ, ∑ y1 : Fˣ, ∑ y2 : Fˣ,
        A1 x1 * A2 x2 * B1 y1 * B2 y2 *
        ψ ((x1 : F) + (x2 : F) + (y1 : F) + (y2 : F)) *
        χ (t * x1 * x2 * y1⁻¹ * y2⁻¹))
    · apply Finset.sum_congr rfl
      intro χ _
      simp only [mul_assoc]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x1 _
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x2 _
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y1 _
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro y2 _
      simp only [MonoidHom.mul_apply, ffCharInv_apply, map_mul, hψ_add]
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x2 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y2 _
      rw [← Finset.mul_sum]
  rw [hsum_chi]
  have hy2_collapse : ∀ x1 x2 y1 : Fˣ,
      (∑ y2 : Fˣ,
        A1 x1 * A2 x2 * B1 y1 * B2 y2 *
        ψ ((x1 : F) + (x2 : F) + (y1 : F) + (y2 : F)) *
        (∑ χ ∈ X_F, χ (t * x1 * x2 * y1⁻¹ * y2⁻¹))) =
      C * (A1 x1 * A2 x2 * B1 y1 * B2 (t * x1 * x2 * y1⁻¹) *
        ψ ((x1 : F) + (x2 : F) + (y1 : F) + ((t * x1 * x2 * y1⁻¹ : Fˣ) : F))) := by
    intro x1 x2 y1
    let y2_star : Fˣ := t * x1 * x2 * y1⁻¹
    have heq_cond : ∀ y2 : Fˣ,
        (∑ χ ∈ X_F, χ (t * x1 * x2 * y1⁻¹ * y2⁻¹)) = if y2 = y2_star then C else 0 := by
      intro y2
      rw [horth]
      have hiff : t * x1 * x2 * y1⁻¹ * y2⁻¹ = 1 ↔ y2 = y2_star := by
        dsimp [y2_star]
        rw [mul_inv_eq_one, eq_comm]
      by_cases hy : y2 = y2_star
      · rw [if_pos hy, if_pos (hiff.mpr hy)]
      · rw [if_neg hy, if_neg (fun h => hy (hiff.mp h))]
    simp_rw [heq_cond, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp [y2_star]
    ring
  simp_rw [hy2_collapse, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ hcard]
  -- Swap `x1, x2, y1` to `(y1, x1, x2)` and substitute `x1 = u * y1` (`Equiv.mulRight y1`):
  trans (∑ y1 : Fˣ, ∑ x1 : Fˣ, ∑ x2 : Fˣ,
      A1 x1 * A2 x2 * B1 y1 * B2 (t * x1 * x2 * y1⁻¹) *
      ψ ((x1 : F) + (x2 : F) + (y1 : F) + ((t * x1 * x2 * y1⁻¹ : Fˣ) : F)))
  · trans (∑ x1 : Fˣ, ∑ y1 : Fˣ, ∑ x2 : Fˣ,
        A1 x1 * A2 x2 * B1 y1 * B2 (t * x1 * x2 * y1⁻¹) *
        ψ ((x1 : F) + (x2 : F) + (y1 : F) + ((t * x1 * x2 * y1⁻¹ : Fˣ) : F)))
    · apply Finset.sum_congr rfl; intro x1 _; rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  trans (∑ y1 : Fˣ, ∑ u : Fˣ, ∑ x2 : Fˣ,
      B2 t * (A1 * B2) u * ((A1 * B1) y1 * ψ (((u : F) + 1) * (y1 : F))) *
      ((A2 * B2) x2 * ψ (((t : F) * (u : F) + 1) * (x2 : F))))
  · apply Finset.sum_congr rfl; intro y1 _
    refine (Fintype.sum_equiv (Equiv.mulRight y1) _ _ ?_).symm
    intro u
    apply Finset.sum_congr rfl; intro x2 _
    have h1 : (Equiv.mulRight y1 u : Fˣ) = u * y1 := rfl
    have h2 : t * (u * y1) * x2 * y1⁻¹ = t * u * x2 := by
      calc t * (u * y1) * x2 * y1⁻¹
          = (t * u * x2) * (y1 * y1⁻¹) := by ac_rfl
        _ = t * u * x2 := by group
    rw [h1, h2]
    have hphase :
        ((u * y1 : Fˣ) : F) + (x2 : F) + (y1 : F) + ((t * u * x2 : Fˣ) : F) =
        ((u : F) + 1) * (y1 : F) + ((t : F) * (u : F) + 1) * (x2 : F) := by
      simp only [Units.val_mul]
      ring
    rw [hphase, hψ_add]
    simp only [MonoidHom.mul_apply, map_mul]
    ring
  · rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    have hinner_x2 : ∀ y1 : Fˣ,
        (∑ x2 : Fˣ,
          B2 t * (A1 * B2) u * ((A1 * B1) y1 * ψ (((u : F) + 1) * (y1 : F))) *
            ((A2 * B2) x2 * ψ (((t : F) * (u : F) + 1) * (x2 : F)))) =
        ((B2 t * (A1 * B2) u) * ((A1 * B1) y1 * ψ (((u : F) + 1) * (y1 : F)))) *
          (∑ x2 : Fˣ, (A2 * B2) x2 * ψ (((t : F) * (u : F) + 1) * (x2 : F))) := by
      intro y1
      rw [← Finset.mul_sum]
    simp_rw [hinner_x2]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold ffShiftedGauss
    ring

/-- Universal Unrestricted Finite-Field First Barnes Identity (`Paper 5` Theorem 1.1(1), eq. `(118)`):
    Holds identically for *every* character quadruple `(A1, A2, B1, B2)` over any finite field `F`
    (covering both the generic non-degenerate regime and all trivial-character boundary strata). -/
theorem ff_first_barnes_universal_identity
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (ψ : F → K) (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (X_F : Finset (Fˣ →* K))
    (horth : ∀ g : Fˣ, (∑ χ ∈ X_F, χ g) =
      if g = 1 then (Fintype.card Fˣ : K) else 0)
    (hcard : (Fintype.card Fˣ : K) ≠ 0)
    (A1 A2 B1 B2 : Fˣ →* K) :
    (Fintype.card Fˣ : K)⁻¹ *
      (∑ χ ∈ X_F,
        ffGaussSum ψ (A1 * χ) * ffGaussSum ψ (A2 * χ) *
        ffGaussSum ψ (B1 * ffCharInv χ) * ffGaussSum ψ (B2 * ffCharInv χ)) =
    (A1 * B2) (-1) *
      (ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A2 * B2) *
        ffJacobiSum (A1 * B2) (ffCharInv (A1 * A2 * B1 * B2)) +
      (open Classical in
        if A1 * B1 = 1 ∧ A2 * B2 = 1 then (Fintype.card Fˣ : K) ^ 2 else 0)) := by
  classical
  have hred := ff_barnes_2F1_hypergeometric_reduction ψ hψ_add X_F horth hcard A1 A2 B1 B2 1
  simp only [map_one, mul_one, Units.val_one, one_mul] at hred
  rw [hred]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset Fˣ)
    (fun u : Fˣ => (A1 * B2) u * ffShiftedGauss ψ (A1 * B1) ((u : F) + 1) *
      ffShiftedGauss ψ (A2 * B2) ((u : F) + 1))
    (Finset.mem_univ (-1 : Fˣ))
  rw [← hsplit]
  -- Term 1: `u = -1`
  have hneg1_val : (((-1 : Fˣ) : F) + 1) = 0 := by simp
  have hterm0 :
      (A1 * B2) (-1) * ffShiftedGauss ψ (A1 * B1) (((-1 : Fˣ) : F) + 1) *
        ffShiftedGauss ψ (A2 * B2) (((-1 : Fˣ) : F) + 1) =
      (A1 * B2) (-1) *
        (if A1 * B1 = 1 ∧ A2 * B2 = 1 then (Fintype.card Fˣ : K) ^ 2 else 0) := by
    rw [hneg1_val, ffShiftedGauss_zero hψ0 (A1 * B1), ffShiftedGauss_zero hψ0 (A2 * B2)]
    by_cases h1 : A1 * B1 = 1 <;> by_cases h2 : A2 * B2 = 1 <;> simp [h1, h2, sq, mul_assoc]
  -- Term 2: `u ∈ univ.erase (-1)` bijects with `v = -(u : F) ∈ F \ {0, 1}`
  have htermRest :
      (∑ u ∈ Finset.univ.erase (-1 : Fˣ),
        (A1 * B2) u * ffShiftedGauss ψ (A1 * B1) ((u : F) + 1) *
          ffShiftedGauss ψ (A2 * B2) ((u : F) + 1)) =
      (A1 * B2) (-1) *
        (ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A2 * B2) *
          ffJacobiSum (A1 * B2) (ffCharInv (A1 * A2 * B1 * B2))) := by
    unfold ffJacobiSum
    have hbij :
        (∑ u ∈ Finset.univ.erase (-1 : Fˣ),
          (A1 * B2) u * ffShiftedGauss ψ (A1 * B1) ((u : F) + 1) *
            ffShiftedGauss ψ (A2 * B2) ((u : F) + 1)) =
        ∑ v ∈ (Finset.univ : Finset F).filter (fun v => v ≠ 0 ∧ v ≠ 1),
          (A1 * B2) (-1) * (ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A2 * B2) *
            (ffEvalChar (A1 * B2) v *
              ffEvalChar (ffCharInv (A1 * A2 * B1 * B2)) (1 - v))) := by
      refine Finset.sum_bij (fun (u : Fˣ) _ => -(u : F)) ?_ ?_ ?_ ?_
      · intro u hu
        have hne : u ≠ -1 := (Finset.mem_erase.mp hu).1
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, neg_ne_zero.mpr u.ne_zero, ?_⟩
        intro hv1
        apply hne
        ext
        simpa [neg_eq_iff_eq_neg] using hv1
      · intro u1 _ u2 _ heq
        ext
        exact neg_inj.mp heq
      · intro v hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨hv0, hv1⟩
        let u : Fˣ := Units.mk0 (-v) (neg_ne_zero.mpr hv0)
        refine ⟨u, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hu
          apply hv1
          have : (-v : F) = (-1 : F) := by simpa [u] using congrArg Units.val hu
          exact neg_inj.mp this
        · dsimp [u]; exact neg_neg v
      · intro u hu
        have hne : u ≠ -1 := (Finset.mem_erase.mp hu).1
        have hw : (u : F) + 1 ≠ 0 := by
          intro h0
          apply hne
          ext
          simpa [add_eq_zero_iff_eq_neg] using h0
        rw [ffShiftedGauss_ne_zero ψ (A1 * B1) hw, ffShiftedGauss_ne_zero ψ (A2 * B2) hw]
        have hu_neg : (A1 * B2) u = (A1 * B2) (-1) * ffEvalChar (A1 * B2) (-(u : F)) := by
          have hmul : u = (-1 : Fˣ) * (-u) := by simp
          have hval : ((-u : Fˣ) : F) = -(u : F) := by simp
          rw [ ← hval, ffEvalChar_unit, ← map_mul, ← hmul]
        have h1mw : (1 : F) - -(u : F) = (u : F) + 1 := by ring
        have hcomb :
            ffEvalChar (ffCharInv (A1 * B1)) ((u : F) + 1) *
              ffEvalChar (ffCharInv (A2 * B2)) ((u : F) + 1) =
            ffEvalChar (ffCharInv (A1 * A2 * B1 * B2)) ((u : F) + 1) := by
          unfold ffEvalChar
          rw [dif_neg hw, dif_neg hw, dif_neg hw]
          simp only [ffCharInv_apply, MonoidHom.mul_apply]
          ring
        rw [hu_neg, h1mw, ← hcomb]
        ring
    rw [hbij, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only
  rw [hterm0, htermRest]
  ring

/-! ### Part 3: Repaired `2x2` Type-II Collision Rectangle (`Paper 5` Theorem 1.2(1)) -/

/-- Repaired `2x2` Collision Rectangle Identity (`Paper 5` Theorem 1.2(1), line 140):
    For `p_{ij} = X - u_i * v_j`, setting `A = p_{11} * p_{22}`,
    `B = X * (p_{12} + p_{21} - p_{11} - p_{22})`, and `C = p_{12} * p_{21}` yields
    `B = X * (u_2 - u_1) * (v_2 - v_1)` and `A + B = C` identically. -/
theorem collision_rectangle_identity (X u1 u2 v1 v2 : Int) :
    let p11 := X - u1 * v1
    let p12 := X - u1 * v2
    let p21 := X - u2 * v1
    let p22 := X - u2 * v2
    let A := p11 * p22
    let B := X * (p12 + p21 - p11 - p22)
    let C := p12 * p21
    B = X * (u2 - u1) * (v2 - v1) ∧ A + B = C := by
  refine ⟨by ring, by ring⟩

/-- Strict ordering and positivity of `B` on every `2x2` collision rectangle with
    `0 < X`, `1 ≤ u1 < u2`, `1 ≤ v1 < v2`. -/
theorem collision_rectangle_strict_ordering {X u1 u2 v1 v2 : Int}
    (hX : 0 < X) (hu1 : 1 ≤ u1) (hu : u1 < u2) (hv1 : 1 ≤ v1) (hv : v1 < v2) :
    0 < X * (u2 - u1) * (v2 - v1) ∧
    (X - u2 * v2) < X - u1 * v2 ∧ (X - u2 * v2) < X - u2 * v1 ∧
    (X - u1 * v2) < X - u1 * v1 ∧ (X - u2 * v1) < X - u1 * v1 := by
  refine ⟨mul_pos (mul_pos hX (sub_pos.mpr hu)) (sub_pos.mpr hv), ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Automatic coprimality `gcd(p11 * p22, p12 * p21) = 1` of the prime collision products `A` and `C`
    whenever the strict ordering `p22 < p12 < p11` and `p22 < p21 < p11` holds on primes. -/
theorem collision_rectangle_automatic_coprimality {p11 p12 p21 p22 : Nat}
    (hp11 : Nat.Prime p11) (hp12 : Nat.Prime p12)
    (hp21 : Nat.Prime p21) (hp22 : Nat.Prime p22)
    (h1 : p22 < p12) (h2 : p12 < p11) (h3 : p22 < p21) (h4 : p21 < p11) :
    Nat.Coprime (p11 * p22) (p12 * p21) := by
  have hc11_12 : Nat.Coprime p11 p12 :=
    (Nat.coprime_primes hp11 hp12).mpr (by omega)
  have hc11_21 : Nat.Coprime p11 p21 :=
    (Nat.coprime_primes hp11 hp21).mpr (by omega)
  have hc22_12 : Nat.Coprime p22 p12 :=
    (Nat.coprime_primes hp22 hp12).mpr (by omega)
  have hc22_21 : Nat.Coprime p22 p21 :=
    (Nat.coprime_primes hp22 hp21).mpr (by omega)
  exact (hc11_12.mul_right hc11_21).symm.mul_right (hc22_12.mul_right hc22_21).symm |>.symm

theorem rectangle_witness_22 :
    Nat.Prime 19 ∧ Nat.Prime 17 ∧ Nat.Prime 13 ∧ Nat.Prime 7 ∧
    (22 * (17 + 13 - 19 - 7) : Int) = 88 ∧ (19 * 7 + 88 : Int) = 17 * 13 := by
  decide

/-! ### Part 4: Exact Rank-1 Shifted Fourth-Trace Identity (`Paper 6`) & Geometric Sum (`Paper 1`) -/

/-- Exact Rank-1 Shifted Fourth-Trace Identity (`Paper 6` Theorem 1.2(1) repaired):
    For any real matrix `C : Matrix ι₁ ι₂ Real`, scalar `σ : Real`, and unit vectors `u₀, v₀`
    (`∑ i, u₀ i ^ 2 = 1`, `∑ j, v₀ j ^ 2 = 1`) satisfying `u₀ᵀ C v₀ = 0`, setting
    `A_{i, j} := C_{i, j} + σ * u₀_i * v₀_j` gives identically
      `Tr((Aᵀ A)^2) - Tr((Cᵀ C)^2) = σ^4 + 2 σ^2 (‖Cᵀ u₀‖_2^2 + ‖C v₀‖_2^2) + 4 σ (u₀ᵀ C Cᵀ C v₀)`,
    retaining the signed cubic cross term `4 σ (u₀ᵀ C Cᵀ C v₀)`. -/
theorem rank1_shifted_fourth_trace_exact_identity
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C : Matrix ι₁ ι₂ Real) (u₀ : ι₁ → Real) (v₀ : ι₂ → Real) (s0 : Real)
    (hu : (∑ i : ι₁, (u₀ i) ^ 2) = 1)
    (hv : (∑ j : ι₂, (v₀ j) ^ 2) = 1)
    (horth : (∑ i : ι₁, ∑ j : ι₂, u₀ i * C i j * v₀ j) = 0) :
    let A : Matrix ι₁ ι₂ Real := fun i j => C i j + s0 * u₀ i * v₀ j
    Matrix.trace ((A.transpose * A) * (A.transpose * A)) -
      Matrix.trace ((C.transpose * C) * (C.transpose * C)) =
    s0 ^ 4 +
      2 * s0 ^ 2 *
        ((∑ j : ι₂, (∑ i : ι₁, u₀ i * C i j) ^ 2) +
          (∑ i : ι₁, (∑ j : ι₂, C i j * v₀ j) ^ 2)) +
      4 * s0 *
        (∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
          u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂) := by
  intro A
  have htr_sym : ∀ M : Matrix ι₁ ι₂ Real,
      Matrix.trace ((M.transpose * M) * (M.transpose * M)) =
        ∑ j₁ : ι₂, ∑ j₂ : ι₂, (∑ i : ι₁, M i j₁ * M i j₂) ^ 2 := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    have hcommM : ∀ j₁ j₂ : ι₂,
        (∑ i : ι₁, M i j₂ * M i j₁) = ∑ i : ι₁, M i j₁ * M i j₂ :=
      fun j₁ j₂ => Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    simp_rw [hcommM, ← sq]
  rw [htr_sym A, htr_sym C]
  let x : ι₂ → Real := fun j => ∑ i : ι₁, u₀ i * C i j
  let y : ι₁ → Real := fun i => ∑ j : ι₂, C i j * v₀ j
  have hAtA : ∀ j₁ j₂ : ι₂,
      (∑ i : ι₁, A i j₁ * A i j₂) =
        (∑ i : ι₁, C i j₁ * C i j₂) +
        s0 * (v₀ j₁ * x j₂ + v₀ j₂ * x j₁) +
        s0 ^ 2 * v₀ j₁ * v₀ j₂ := by
    intro j₁ j₂
    have hexp : ∀ i : ι₁,
        A i j₁ * A i j₂ =
          C i j₁ * C i j₂ +
          s0 * v₀ j₁ * (u₀ i * C i j₂) +
          s0 * v₀ j₂ * (u₀ i * C i j₁) +
          (s0 ^ 2 * v₀ j₁ * v₀ j₂) * (u₀ i) ^ 2 := by
      intro i; dsimp [A]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hu]
    dsimp [x]; ring
  simp_rw [hAtA]
  have hx_orth : (∑ j : ι₂, x j * v₀ j) = 0 := by
    dsimp [x]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact horth
  have hdiff_sum :
      (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        (((∑ i : ι₁, C i j₁ * C i j₂) + s0 * (v₀ j₁ * x j₂ + v₀ j₂ * x j₁) +
          s0 ^ 2 * v₀ j₁ * v₀ j₂) ^ 2 -
        (∑ i : ι₁, C i j₁ * C i j₂) ^ 2)) =
      s0 ^ 4 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (v₀ j₂) ^ 2) +
      2 * s0 ^ 2 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (x j₂) ^ 2) +
      2 * s0 ^ 2 * (∑ j₁ : ι₂, x j₁ * v₀ j₁) ^ 2 +
      2 * s0 ^ 2 * (∑ i : ι₁, (y i) ^ 2) +
      4 * s0 ^ 3 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, x j₂ * v₀ j₂) +
      4 * s0 * (∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
        u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂) := by
    have hpt : ∀ j₁ j₂ : ι₂,
        (((∑ i : ι₁, C i j₁ * C i j₂) + s0 * (v₀ j₁ * x j₂ + v₀ j₂ * x j₁) +
          s0 ^ 2 * v₀ j₁ * v₀ j₂) ^ 2 -
        (∑ i : ι₁, C i j₁ * C i j₂) ^ 2) =
        s0 ^ 4 * (v₀ j₁) ^ 2 * (v₀ j₂) ^ 2 +
        s0 ^ 2 * ((v₀ j₁) ^ 2 * (x j₂) ^ 2 + (v₀ j₂) ^ 2 * (x j₁) ^ 2) +
        2 * s0 ^ 2 * (x j₁ * v₀ j₁) * (x j₂ * v₀ j₂) +
        2 * s0 ^ 2 * (∑ i : ι₁, C i j₁ * C i j₂) * v₀ j₁ * v₀ j₂ +
        2 * s0 ^ 3 * ((v₀ j₁) ^ 2 * (x j₂ * v₀ j₂) + (v₀ j₂) ^ 2 * (x j₁ * v₀ j₁)) +
        2 * s0 * ((∑ i : ι₁, C i j₁ * C i j₂) * v₀ j₁ * x j₂ +
          (∑ i : ι₁, C i j₁ * C i j₂) * v₀ j₂ * x j₁) := by
      intro j₁ j₂; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have s1 : (∑ j₁ : ι₂, ∑ j₂ : ι₂, s0 ^ 4 * (v₀ j₁) ^ 2 * (v₀ j₂) ^ 2) =
        s0 ^ 4 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (v₀ j₂) ^ 2) := by
      have hs1 : ∀ j₁ : ι₂,
          (∑ j₂ : ι₂, s0 ^ 4 * (v₀ j₁) ^ 2 * (v₀ j₂) ^ 2) =
            (s0 ^ 4 * (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (v₀ j₂) ^ 2) := fun j₁ => by
        rw [← Finset.mul_sum]
      simp_rw [hs1]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have s2 : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        s0 ^ 2 * ((v₀ j₁) ^ 2 * (x j₂) ^ 2 + (v₀ j₂) ^ 2 * (x j₁) ^ 2)) =
        2 * s0 ^ 2 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (x j₂) ^ 2) := by
      have s2a : (∑ j₁ : ι₂, ∑ j₂ : ι₂, s0 ^ 2 * ((v₀ j₁) ^ 2 * (x j₂) ^ 2)) =
          s0 ^ 2 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (x j₂) ^ 2) := by
        have hs2a : ∀ j₁ : ι₂,
            (∑ j₂ : ι₂, s0 ^ 2 * ((v₀ j₁) ^ 2 * (x j₂) ^ 2)) =
              (s0 ^ 2 * (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (x j₂) ^ 2) := fun j₁ => by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]
        simp_rw [hs2a]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      have s2b : (∑ j₁ : ι₂, ∑ j₂ : ι₂, s0 ^ 2 * ((v₀ j₂) ^ 2 * (x j₁) ^ 2)) =
          s0 ^ 2 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, (x j₂) ^ 2) := by
        rw [Finset.sum_comm]; exact s2a
      simp_rw [mul_add, Finset.sum_add_distrib, s2a, s2b]; ring
    have s3 : (∑ j₁ : ι₂, ∑ j₂ : ι₂, 2 * s0 ^ 2 * (x j₁ * v₀ j₁) * (x j₂ * v₀ j₂)) =
        2 * s0 ^ 2 * (∑ j₁ : ι₂, x j₁ * v₀ j₁) ^ 2 := by
      have hs3 : ∀ j₁ : ι₂,
          (∑ j₂ : ι₂, 2 * s0 ^ 2 * (x j₁ * v₀ j₁) * (x j₂ * v₀ j₂)) =
            (2 * s0 ^ 2 * (x j₁ * v₀ j₁)) * (∑ j₂ : ι₂, x j₂ * v₀ j₂) := fun j₁ => by
        rw [← Finset.mul_sum]
      simp_rw [hs3]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have s4 : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        2 * s0 ^ 2 * (∑ i : ι₁, C i j₁ * C i j₂) * v₀ j₁ * v₀ j₂) =
        2 * s0 ^ 2 * (∑ i : ι₁, (y i) ^ 2) := by
      trans (∑ i : ι₁, 2 * s0 ^ 2 * (y i) ^ 2)
      · trans (∑ j₁ : ι₂, ∑ j₂ : ι₂, ∑ i : ι₁,
            2 * s0 ^ 2 * (C i j₁ * v₀ j₁) * (C i j₂ * v₀ j₂))
        · apply Finset.sum_congr rfl; intro j₁ _
          apply Finset.sum_congr rfl; intro j₂ _
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
        · rw [Finset.sum_comm]
          trans (∑ j₂ : ι₂, ∑ i : ι₁, ∑ j₁ : ι₂,
              2 * s0 ^ 2 * (C i j₁ * v₀ j₁) * (C i j₂ * v₀ j₂))
          · apply Finset.sum_congr rfl; intro j₂ _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            have hs4 : ∀ j₂ : ι₂,
                (∑ j₁ : ι₂, 2 * s0 ^ 2 * (C i j₁ * v₀ j₁) * (C i j₂ * v₀ j₂)) =
                  (∑ j₁ : ι₂, 2 * s0 ^ 2 * (C i j₁ * v₀ j₁)) * (C i j₂ * v₀ j₂) := fun j₂ => by
              rw [← Finset.sum_mul]
            simp_rw [hs4]
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            dsimp [y]
            ring
      · rw [← Finset.mul_sum]
    have s5 : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        2 * s0 ^ 3 * ((v₀ j₁) ^ 2 * (x j₂ * v₀ j₂) + (v₀ j₂) ^ 2 * (x j₁ * v₀ j₁))) =
        4 * s0 ^ 3 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, x j₂ * v₀ j₂) := by
      have s5a : (∑ j₁ : ι₂, ∑ j₂ : ι₂, 2 * s0 ^ 3 * ((v₀ j₁) ^ 2 * (x j₂ * v₀ j₂))) =
          2 * s0 ^ 3 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, x j₂ * v₀ j₂) := by
        have hs5a : ∀ j₁ : ι₂,
            (∑ j₂ : ι₂, 2 * s0 ^ 3 * ((v₀ j₁) ^ 2 * (x j₂ * v₀ j₂))) =
              (2 * s0 ^ 3 * (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, x j₂ * v₀ j₂) := fun j₁ => by
          simp_rw [← mul_assoc (2 * s0 ^ 3) ((v₀ j₁) ^ 2) _]
          rw [← Finset.mul_sum]
        simp_rw [hs5a]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      have s5b : (∑ j₁ : ι₂, ∑ j₂ : ι₂, 2 * s0 ^ 3 * ((v₀ j₂) ^ 2 * (x j₁ * v₀ j₁))) =
          2 * s0 ^ 3 * (∑ j₁ : ι₂, (v₀ j₁) ^ 2) * (∑ j₂ : ι₂, x j₂ * v₀ j₂) := by
        rw [Finset.sum_comm]; exact s5a
      simp_rw [mul_add, Finset.sum_add_distrib, s5a, s5b]; ring
    have s6 : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        2 * s0 * ((∑ i : ι₁, C i j₁ * C i j₂) * v₀ j₁ * x j₂ +
          (∑ i : ι₁, C i j₁ * C i j₂) * v₀ j₂ * x j₁)) =
        4 * s0 * (∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
          u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂) := by
      have s6b : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
          2 * s0 * ((∑ i₂ : ι₁, C i₂ j₁ * C i₂ j₂) * v₀ j₂ * x j₁)) =
          2 * s0 * (∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
            u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂) := by
        dsimp [x]
        rw [Finset.mul_sum]
        trans (∑ j₁ : ι₂, ∑ i₁ : ι₁, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
            2 * s0 * (u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂))
        · apply Finset.sum_congr rfl; intro j₁ _
          trans (∑ j₂ : ι₂, ∑ i₁ : ι₁, ∑ i₂ : ι₁,
              2 * s0 * (u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂))
          · apply Finset.sum_congr rfl; intro j₂ _
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i₁ _
            apply Finset.sum_congr rfl; intro i₂ _; ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i₁ _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i₁ _
          simp_rw [← Finset.mul_sum]
      have s6a : (∑ j₁ : ι₂, ∑ j₂ : ι₂,
          2 * s0 * ((∑ i₂ : ι₁, C i₂ j₁ * C i₂ j₂) * v₀ j₁ * x j₂)) =
          2 * s0 * (∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
            u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂) := by
        rw [Finset.sum_comm]
        have hcomm : ∀ j₂ j₁ : ι₂,
            (∑ i₂ : ι₁, C i₂ j₂ * C i₂ j₁) = (∑ i₂ : ι₁, C i₂ j₁ * C i₂ j₂) := by
          intro j₂ j₁; apply Finset.sum_congr rfl; intro i₂ _; ring
        simp_rw [hcomm]
        exact s6b
      simp_rw [mul_add, Finset.sum_add_distrib, s6a, s6b]; ring
    rw [s1, s2, s3, s4, s5, s6]
  have hsub :
      (∑ j₁ : ι₂, ∑ j₂ : ι₂,
        ((∑ i : ι₁, C i j₁ * C i j₂) + s0 * (v₀ j₁ * x j₂ + v₀ j₂ * x j₁) +
          s0 ^ 2 * v₀ j₁ * v₀ j₂) ^ 2) -
      (∑ j₁ : ι₂, ∑ j₂ : ι₂, (∑ i : ι₁, C i j₁ * C i j₂) ^ 2) =
      ∑ j₁ : ι₂, ∑ j₂ : ι₂,
        (((∑ i : ι₁, C i j₁ * C i j₂) + s0 * (v₀ j₁ * x j₂ + v₀ j₂ * x j₁) +
          s0 ^ 2 * v₀ j₁ * v₀ j₂) ^ 2 -
        (∑ i : ι₁, C i j₁ * C i j₂) ^ 2) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hsub, hdiff_sum, hv, hx_orth]
  dsimp [x, y]
  ring

/-- Concrete `3x3` non-negative symmetric matrix counterexample (`GoldbachAudit.lean`):
    when row/column residuals are `Θ(σ)`, the negative cubic cross term reduces the fourth-trace
    difference to `(15 / 28) * σ^4 < σ^4`. -/
def auditVecW : Fin 3 → Int := ![1, 4, 2]
def auditMatA84 : Matrix (Fin 3) (Fin 3) Int := !![0, 168, 0; 168, 0, 0; 0, 0, 105]
def auditMatP84 : Matrix (Fin 3) (Fin 3) Int := fun i j => 4 * auditVecW i * auditVecW j
def auditTrace4 (M : Matrix (Fin 3) (Fin 3) Int) : Int :=
  Matrix.trace ((M * M) * (M * M))

set_option maxHeartbeats 2000000 in
theorem fourth_trace_counterexample_15_div_28 :
    (∑ i, ∑ j, auditVecW i * (auditMatA84 - auditMatP84) i j * auditVecW j) = 0 ∧
    28 * (auditTrace4 auditMatA84 - auditTrace4 (auditMatA84 - auditMatP84)) =
      15 * (84 : Int) ^ 4 := by
  constructor
  · norm_num [Fin.sum_univ_succ, auditMatA84, auditMatP84, auditVecW]
  · norm_num [auditTrace4, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_succ, auditMatA84, auditMatP84, auditVecW]

/-- Repaired Dyadic-Triadic Geometric Sum Identity (`Paper 1` Theorem 1.5(2), line 517):
    `2 + (1 / 2) * ∑_{k = 1}^h (4 / 3)^k = 2 + 2 * ((4 / 3)^h - 1) = 2 * (4 / 3)^h` for all `h`. -/
theorem dyadic_triadic_geometric_sum_identity (h : Nat) :
    (2 : Rat) + (1 / 2 : Rat) * (∑ k ∈ Finset.Icc 1 h, ((4 / 3 : Rat) ^ k)) =
      2 + 2 * (((4 / 3 : Rat) ^ h) - 1) ∧
    (2 : Rat) + 2 * (((4 / 3 : Rat) ^ h) - 1) = 2 * ((4 / 3 : Rat) ^ h) := by
  refine ⟨?_, by ring⟩
  induction h with
  | zero =>
    have hempty : Finset.Icc 1 0 = (∅ : Finset Nat) := by decide
    rw [hempty]
    norm_num
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpow : ((4 / 3 : Rat) ^ (m + 1)) = (4 / 3 : Rat) * ((4 / 3 : Rat) ^ m) := by ring
    linarith

/-! ### Part 5: Real-Cutoff `⌊Y⌋ + 1` Equivalence & Opposite-Sign Triprimes (`Paper 7`) -/

/-- Exact equivalence `Y < (d : Real) ↔ ⌊Y⌋₊ + 1 ≤ d` for every real cutoff `Y ≥ 0`
    (`Paper 7` Section 1, eq. `(80)-(88)` repaired). -/
theorem real_cutoff_lt_nat_iff_floor_add_one_le {Y : Real} {d : Nat} (hY : 0 ≤ Y) :
    Y < (d : Real) ↔ Nat.floor Y + 1 ≤ d := by
  rw [← Nat.floor_lt hY]
  omega

/-- Super-`Y` Triprime Negative-Sign Theorem (`Paper 7` Theorem 1.4(vii) & Review Section 7.4):
    Whenever `1 ≤ U ≤ Y`, `V ≤ Y`, and `Y < q1 < q2 < q3` (`q1, q2, q3` prime),
    `muIIUV U V (q1 * q2 * q3) = 0` while the `6` proper divisors `> Y` evaluate
    `K_UV U V Y (q1 * q2 * q3) = -log(q1 * q2 * q3) < 0`. -/
theorem K_UV_super_Y_triprime_neg {U V Y q1 q2 q3 : Nat}
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hUY : U ≤ Y) (hVY : V ≤ Y)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hYq1 : Y < q1) (h12 : q1 < q2) (h23 : q2 < q3) :
    K_UV U V Y (q1 * q2 * q3) = -Real.log ((q1 * q2 * q3 : Nat) : Real) ∧
    K_UV U V Y (q1 * q2 * q3) < 0 := by
  have hUq1 : U < q1 := lt_of_le_of_lt hUY hYq1
  have hVq1 : V < q1 := lt_of_le_of_lt hVY hYq1
  have h13 : q1 < q3 := lt_trans h12 h23
  have hq1_gt1 : 1 < q1 := hq1.one_lt
  have hq2_gt1 : 1 < q2 := hq2.one_lt
  have hq3_gt1 : 1 < q3 := hq3.one_lt
  have h12_gt_q2 : q2 < q1 * q2 := by nlinarith
  have h13_gt_q3 : q3 < q1 * q3 := by nlinarith
  have h12_lt_13 : q1 * q2 < q1 * q3 := by nlinarith
  have h13_lt_23 : q1 * q3 < q2 * q3 := by nlinarith
  have h23_lt_123 : q2 * q3 < q1 * q2 * q3 := by nlinarith
  have h12_ne_q3 : q1 * q2 ≠ q3 := by
    intro heq
    have : q1 ∣ q3 := ⟨q2, heq.symm⟩
    rcases (Nat.dvd_prime hq3).mp this with rfl | rfl <;> omega
  have hnm_q1 : q1 ∉ ({q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hnm_q2 : q2 ∉ ({q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hnm_q3 : q3 ∉ ({q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12_ne_q3.symm, by omega, by omega, by omega⟩
  have hnm_12 : q1 * q2 ∉ ({q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega⟩
  have hnm_13 : q1 * q3 ∉ ({q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega⟩
  have hnm_23 : q2 * q3 ∉ ({q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_singleton]; omega
  have hdiv_q1 : (q1 * q2 * q3) / q1 = q2 * q3 := by
    have : q1 * q2 * q3 = q1 * (q2 * q3) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq1.pos]
  have hdiv_q2 : (q1 * q2 * q3) / q2 = q1 * q3 := by
    have : q1 * q2 * q3 = q2 * (q1 * q3) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq2.pos]
  have hdiv_q3 : (q1 * q2 * q3) / q3 = q1 * q2 := Nat.mul_div_cancel _ hq3.pos
  have hdiv_12 : (q1 * q2 * q3) / (q1 * q2) = q3 :=
    Nat.mul_div_cancel_left _ (Nat.mul_pos hq1.pos hq2.pos)
  have hdiv_13 : (q1 * q2 * q3) / (q1 * q3) = q2 := by
    have : q1 * q2 * q3 = (q1 * q3) * q2 := by ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq1.pos hq3.pos)]
  have hdiv_23 : (q1 * q2 * q3) / (q2 * q3) = q1 := by
    have : q1 * q2 * q3 = (q2 * q3) * q1 := by ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq2.pos hq3.pos)]
  have hdiv_123 : (q1 * q2 * q3) / (q1 * q2 * q3) = 1 :=
    Nat.div_self (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos)
  have hmuII : muIIUV U V (q1 * q2 * q3) = 0 := by
    unfold muIIUV
    simp only [← Finset.mul_sum]
    have hfiltU :
        (q1 * q2 * q3).divisors.filter (fun u => U < u) =
          {q1, q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} := by
      rw [divisors_of_three_primes_ordered hq1 hq2 hq3 h12 h23]
      ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hdU⟩
        · omega
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hUq1⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), by omega⟩
    have hinner_neg1 : ∀ w : Nat, 1 < w → (∀ v ∈ w.divisors, v ≠ 1 → V < v) →
        (∑ v ∈ w.divisors.filter (fun v => V < v), moebius v) = -1 := by
      intro w hw1 hallV
      have hw0 : w ≠ 0 := by omega
      have h1mem : (1 : Nat) ∈ w.divisors := Nat.mem_divisors.mpr ⟨one_dvd w, hw0⟩
      have hfilt_eq : w.divisors.filter (fun v => V < v) = w.divisors.erase 1 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hv, hVv⟩
          refine ⟨?_, hv⟩
          intro hv1; subst hv1; omega
        · rintro ⟨hne1, hv⟩
          exact ⟨hv, hallV v hv hne1⟩
      rw [hfilt_eq]
      have htot := sum_moebius_divisors w
      rw [if_neg (by omega : w ≠ 1), ← Finset.add_sum_erase w.divisors _ h1mem,
          ArithmeticFunction.moebius_apply_one] at htot
      omega
    have hf_1 : (1 : Nat).divisors.filter (fun v => V < v) = ∅ := by ext v; simp; omega
    have hf_p : ∀ {p : Nat}, Nat.Prime p → V < p →
        (∑ v ∈ p.divisors.filter (fun v => V < v), moebius v) = -1 := by
      intro p hp hVp
      apply hinner_neg1 p hp.one_lt
      intro v hv hne1; rw [hp.divisors] at hv; simp at hv; rcases hv with rfl | rfl
      · exact False.elim (hne1 rfl)
      · exact hVp
    have hf_pq : ∀ {a b : Nat}, Nat.Prime a → Nat.Prime b → a < b → V < a →
        (∑ v ∈ (a * b).divisors.filter (fun v => V < v), moebius v) = -1 := by
      intro a b ha hb hab hVa
      have ha1 := ha.one_lt; have hb1 := hb.one_lt
      have hab_gt : b < a * b := by nlinarith
      apply hinner_neg1 (a * b) (by omega)
      intro v hv hne1; rw [divisors_of_prime_mul_prime ha hb hab] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact False.elim (hne1 rfl)
      · exact hVa
      · omega
      · omega
    rw [hfiltU, Finset.sum_insert hnm_q1, Finset.sum_insert hnm_q2, Finset.sum_insert hnm_q3,
        Finset.sum_insert hnm_12, Finset.sum_insert hnm_13, Finset.sum_insert hnm_23,
        Finset.sum_singleton,
        hdiv_q1, hdiv_q2, hdiv_q3, hdiv_12, hdiv_13, hdiv_23, hdiv_123,
        hf_pq hq2 hq3 h23 (by omega), hf_pq hq1 hq3 h13 hVq1, hf_pq hq1 hq2 h12 hVq1,
        hf_p hq3 (by omega), hf_p hq2 (by omega), hf_p hq1 hVq1,
        hf_1, Finset.sum_empty]
    have hm1 : moebius q1 = -1 := ArithmeticFunction.moebius_apply_prime hq1
    have hm2 : moebius q2 = -1 := ArithmeticFunction.moebius_apply_prime hq2
    have hm3 : moebius q3 = -1 := ArithmeticFunction.moebius_apply_prime hq3
    have hm12 : moebius (q1 * q2) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq2 h12, hm1]; ring
    have hm13 : moebius (q1 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq3 h13, hm1]; ring
    have hm23 : moebius (q2 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq2.pos (dvd_refl q2) hq3 h23, hm2]; ring
    rw [hm1, hm2, hm3, hm12, hm13, hm23]
    norm_num
  have hsup : superYProperSum Y (q1 * q2 * q3) =
      -Real.log ((q1 * q2 * q3 : Nat) : Real) := by
    have hnotpp : ¬ IsPrimePow (q1 * q2 * q3) := by
      rw [isPrimePow_nat_iff]
      rintro ⟨p, k, hp, hk, heq⟩
      have hd1 : q1 ∣ p ^ k := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hd2 : q2 ∣ p ^ k := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hp1 : q1 = p := (Nat.prime_dvd_prime_iff_eq hq1 hp).mp (hq1.prime.dvd_of_dvd_pow hd1)
      have hp2 : q2 = p := (Nat.prime_dvd_prime_iff_eq hq2 hp).mp (hq2.prime.dvd_of_dvd_pow hd2)
      omega
    have hvon := sum_moebius_mul_log_eq_zero_of_not_isPrimePow hnotpp
    have hmnz : q1 * q2 * q3 ≠ 0 := by omega
    have hprop_filt :
        (q1 * q2 * q3).properDivisors.filter (fun d => Y < d) =
          (q1 * q2 * q3).properDivisors.erase 1 := by
      ext d; simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_properDivisors]
      constructor
      · rintro ⟨⟨hdvd, hlt⟩, hYd⟩
        refine ⟨?_, hdvd, hlt⟩
        intro hd1; subst hd1; omega
      · rintro ⟨hne1, hdvd, hlt⟩
        have hmem : d ∈ (q1 * q2 * q3).divisors := Nat.mem_divisors.mpr ⟨hdvd, hmnz⟩
        rw [divisors_of_three_primes_ordered hq1 hq2 hq3 h12 h23] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        refine ⟨⟨hdvd, hlt⟩, ?_⟩
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hne1 rfl)
        · exact hYq1
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact False.elim ((lt_irrefl _) hlt)
    unfold superYProperSum
    rw [hprop_filt]
    have h1_prop : (1 : Nat) ∈ (q1 * q2 * q3).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
    have hdiv_ins : insert (q1 * q2 * q3) (q1 * q2 * q3).properDivisors =
        (q1 * q2 * q3).divisors :=
      Nat.insert_self_properDivisors hmnz
    have hnot_prop : (q1 * q2 * q3) ∉ (q1 * q2 * q3).properDivisors :=
      fun h => (lt_irrefl _) (Nat.mem_properDivisors.mp h).2
    have hm123 : moebius (q1 * q2 * q3) = -1 := by
      have hm1 : moebius q1 = -1 := ArithmeticFunction.moebius_apply_prime hq1
      have hm12 : moebius (q1 * q2) = 1 := by
        rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq2 h12, hm1]; ring
      have hm3 : moebius q3 = -1 := ArithmeticFunction.moebius_apply_prime hq3
      have h12_not_dvd : ¬ (q3 ∣ q1 * q2) := by
        intro hd
        rcases hq3.prime.dvd_mul.mp hd with h1 | h2
        · have := Nat.le_of_dvd hq1.pos h1; omega
        · have := Nat.le_of_dvd hq2.pos h2; omega
      have hcop : Nat.Coprime (q1 * q2) q3 := (hq3.coprime_iff_not_dvd.mpr h12_not_dvd).symm
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, hm12, hm3]; ring
    rw [← hdiv_ins, Finset.sum_insert hnot_prop,
        ← Finset.add_sum_erase _ _ h1_prop] at hvon
    simp only [hm123, Int.cast_neg, Int.cast_one, Nat.cast_one, Real.log_one, mul_zero,
      zero_add] at hvon
    linarith
  have hK : K_UV U V Y (q1 * q2 * q3) = -Real.log ((q1 * q2 * q3 : Nat) : Real) := by
    unfold K_UV
    rw [hmuII, hsup]
    norm_num
  refine ⟨hK, ?_⟩
  rw [hK]
  have hlog_pos : (0 : Real) < Real.log ((q1 * q2 * q3 : Nat) : Real) := by
    apply Real.log_pos
    have : 1 < q1 * q2 * q3 := by omega
    exact_mod_cast this
  linarith

/-- Sub-`V` Pairwise-Super-`Y` Triprime Positive-Sign Theorem (`Paper 7` Review Section 7.4):
    Whenever `1 ≤ U < q1 < q2 < q3 ≤ V ≤ Y < q1 * q2` (`q1, q2, q3` prime),
    `muIIUV U V (q1 * q2 * q3) = -3` while the `3` proper semiprime divisors `> Y` evaluate
    `K_UV U V Y (q1 * q2 * q3) = +log(q1 * q2 * q3) > 0`. -/
theorem K_UV_sub_V_super_Y_triprime_pos {U V Y q1 q2 q3 : Nat}
    (hU : 1 ≤ U) (hVY : V ≤ Y)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hUq1 : U < q1) (h12 : q1 < q2) (h23 : q2 < q3) (hq3V : q3 ≤ V)
    (hY12 : Y < q1 * q2) :
    K_UV U V Y (q1 * q2 * q3) = Real.log ((q1 * q2 * q3 : Nat) : Real) ∧
    0 < K_UV U V Y (q1 * q2 * q3) := by
  have h13 : q1 < q3 := lt_trans h12 h23
  have hq1_gt1 : 1 < q1 := hq1.one_lt
  have hq2_gt1 : 1 < q2 := hq2.one_lt
  have hq3_gt1 : 1 < q3 := hq3.one_lt
  have h12_gt_q2 : q2 < q1 * q2 := by nlinarith
  have h12_lt_13 : q1 * q2 < q1 * q3 := by nlinarith
  have h13_lt_23 : q1 * q3 < q2 * q3 := by nlinarith
  have h23_lt_123 : q2 * q3 < q1 * q2 * q3 := by nlinarith
  have h12_ne_q3 : q1 * q2 ≠ q3 := by omega
  have hnm_q1 : q1 ∉ ({q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hnm_q2 : q2 ∉ ({q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hnm_q3 : q3 ∉ ({q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12_ne_q3.symm, by omega, by omega, by omega⟩
  have hnm_12 : q1 * q2 ∉ ({q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega⟩
  have hnm_13 : q1 * q3 ∉ ({q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega⟩
  have hnm_23 : q2 * q3 ∉ ({q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_singleton]; omega
  have hdiv_q1 : (q1 * q2 * q3) / q1 = q2 * q3 := by
    have : q1 * q2 * q3 = q1 * (q2 * q3) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq1.pos]
  have hdiv_q2 : (q1 * q2 * q3) / q2 = q1 * q3 := by
    have : q1 * q2 * q3 = q2 * (q1 * q3) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq2.pos]
  have hdiv_q3 : (q1 * q2 * q3) / q3 = q1 * q2 := Nat.mul_div_cancel _ hq3.pos
  have hdiv_12 : (q1 * q2 * q3) / (q1 * q2) = q3 :=
    Nat.mul_div_cancel_left _ (Nat.mul_pos hq1.pos hq2.pos)
  have hdiv_13 : (q1 * q2 * q3) / (q1 * q3) = q2 := by
    have : q1 * q2 * q3 = (q1 * q3) * q2 := by ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq1.pos hq3.pos)]
  have hdiv_23 : (q1 * q2 * q3) / (q2 * q3) = q1 := by
    have : q1 * q2 * q3 = (q2 * q3) * q1 := by ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq2.pos hq3.pos)]
  have hdiv_123 : (q1 * q2 * q3) / (q1 * q2 * q3) = 1 :=
    Nat.div_self (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos)
  have hmuII : muIIUV U V (q1 * q2 * q3) = -3 := by
    unfold muIIUV
    simp only [← Finset.mul_sum]
    have hfiltU :
        (q1 * q2 * q3).divisors.filter (fun u => U < u) =
          {q1, q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} := by
      rw [divisors_of_three_primes_ordered hq1 hq2 hq3 h12 h23]
      ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hdU⟩
        · omega
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hUq1⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), by omega⟩
    have hf_1 : (1 : Nat).divisors.filter (fun v => V < v) = ∅ := by ext v; simp; omega
    have hf_le : ∀ {p : Nat}, Nat.Prime p → p ≤ V →
        p.divisors.filter (fun v => V < v) = ∅ := by
      intro p hp hpV; rw [hp.divisors]; ext v; simp; omega
    have hf_semi : ∀ {a b : Nat}, Nat.Prime a → Nat.Prime b → a < b → b ≤ V → V < a * b →
        (a * b).divisors.filter (fun v => V < v) = {a * b} := by
      intro a b ha hb hab hbV hVab
      rw [divisors_of_prime_mul_prime ha hb hab]
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
        · omega
        · omega
        · omega
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hVab⟩
    rw [hfiltU, Finset.sum_insert hnm_q1, Finset.sum_insert hnm_q2, Finset.sum_insert hnm_q3,
        Finset.sum_insert hnm_12, Finset.sum_insert hnm_13, Finset.sum_insert hnm_23,
        Finset.sum_singleton,
        hdiv_q1, hdiv_q2, hdiv_q3, hdiv_12, hdiv_13, hdiv_23, hdiv_123,
        hf_semi hq2 hq3 h23 hq3V (by omega),
        hf_semi hq1 hq3 h13 hq3V (by omega),
        hf_semi hq1 hq2 h12 (by omega) (by omega),
        hf_le hq3 hq3V, hf_le hq2 (by omega), hf_le hq1 (by omega), hf_1]
    simp only [Finset.sum_singleton, Finset.sum_empty]
    have hm1 : moebius q1 = -1 := ArithmeticFunction.moebius_apply_prime hq1
    have hm2 : moebius q2 = -1 := ArithmeticFunction.moebius_apply_prime hq2
    have hm3 : moebius q3 = -1 := ArithmeticFunction.moebius_apply_prime hq3
    have hm12 : moebius (q1 * q2) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq2 h12, hm1]; ring
    have hm13 : moebius (q1 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq3 h13, hm1]; ring
    have hm23 : moebius (q2 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq2.pos (dvd_refl q2) hq3 h23, hm2]; ring
    rw [hm1, hm2, hm3, hm12, hm13, hm23]
    norm_num
  have hsup : superYProperSum Y (q1 * q2 * q3) =
      -2 * Real.log ((q1 * q2 * q3 : Nat) : Real) := by
    have hmnz : q1 * q2 * q3 ≠ 0 := by omega
    have hprop_eq :
        (q1 * q2 * q3).properDivisors.filter (fun d => Y < d) =
          {q1 * q2, q1 * q3, q2 * q3} := by
      ext d; simp only [Finset.mem_filter, Nat.mem_properDivisors,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, hlt⟩, hYd⟩
        have hmem : d ∈ (q1 * q2 * q3).divisors := Nat.mem_divisors.mpr ⟨hdvd, hmnz⟩
        rw [divisors_of_three_primes_ordered hq1 hq2 hq3 h12 h23] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim ((lt_irrefl _) hlt)
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨dvd_mul_right _ _, by omega⟩, hY12⟩
        · exact ⟨⟨⟨q2, by ring⟩, by omega⟩, by omega⟩
        · exact ⟨⟨⟨q1, by ring⟩, by omega⟩, by omega⟩
    unfold superYProperSum
    rw [hprop_eq]
    have hn1 : q1 * q2 ∉ ({q1 * q3, q2 * q3} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by omega, by omega⟩
    have hn2 : q1 * q3 ∉ ({q2 * q3} : Finset Nat) := by
      simp only [Finset.mem_singleton]; omega
    have hm1 : moebius q1 = -1 := ArithmeticFunction.moebius_apply_prime hq1
    have hm2 : moebius q2 = -1 := ArithmeticFunction.moebius_apply_prime hq2
    have hm12 : moebius (q1 * q2) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq2 h12, hm1]; ring
    have hm13 : moebius (q1 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq3 h13, hm1]; ring
    have hm23 : moebius (q2 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq2.pos (dvd_refl q2) hq3 h23, hm2]; ring
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton,
        hm12, hm13, hm23]
    have hq10 : (q1 : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq1.ne_zero
    have hq20 : (q2 : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq2.ne_zero
    have hq30 : (q3 : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq3.ne_zero
    have h120 : ((q1 : Real) * (q2 : Real)) ≠ 0 := mul_ne_zero hq10 hq20
    push_cast
    rw [Real.log_mul hq10 hq20, Real.log_mul hq10 hq30, Real.log_mul hq20 hq30,
        Real.log_mul h120 hq30, Real.log_mul hq10 hq20]
    ring
  have hK : K_UV U V Y (q1 * q2 * q3) = Real.log ((q1 * q2 * q3 : Nat) : Real) := by
    unfold K_UV
    rw [hmuII, hsup]
    norm_num
    ring
  refine ⟨hK, ?_⟩
  rw [hK]
  apply Real.log_pos
  have : 1 < q1 * q2 * q3 := by omega
  exact_mod_cast this

/-- Concrete regression witnesses covering `Paper 7` Sections 7.2 & 7.4:
    `K_UV 3 12 36 35 = 0`, `K_UV 100 10 1000 221 = 0`,
    `K_UV 3 20 60 (11 * 13 * 17) = +log(11 * 13 * 17)`, and
    `K_UV 3 20 60 (67 * 71 * 73) = -log(67 * 71 * 73)`. -/
theorem paper7_boundary_and_opposite_sign_triprime_witnesses :
    K_UV 3 12 36 35 = 0 ∧
    K_UV 100 10 1000 (13 * 17) = 0 ∧
    K_UV 3 20 60 (11 * 13 * 17) = Real.log ((11 * 13 * 17 : Nat) : Real) ∧
    K_UV 3 20 60 (67 * 71 * 73) = -Real.log ((67 * 71 * 73 : Nat) : Real) := by
  have h1 := K_UV_semiprime_closed_form (U := 3) (V := 12) (Y := 36)
    (q1 := 5) (q2 := 7) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1
  have h2 := K_UV_semiprime_closed_form (U := 100) (V := 10) (Y := 1000)
    (q1 := 13) (q2 := 17) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2
  have h3 := (K_UV_sub_V_super_Y_triprime_pos (U := 3) (V := 20) (Y := 60)
    (q1 := 11) (q2 := 13) (q3 := 17) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)).1
  have h4 := (K_UV_super_Y_triprime_neg (U := 3) (V := 20) (Y := 60)
    (q1 := 67) (q2 := 71) (q3 := 73) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)).1
  exact ⟨h1, h2, h3, h4⟩

end GoldbachZfcReduction
