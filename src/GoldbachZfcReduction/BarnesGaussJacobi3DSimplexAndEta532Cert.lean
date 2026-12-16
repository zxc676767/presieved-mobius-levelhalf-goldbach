/-
Module 25: Finite-Field Gauss Reflection & Non-Degenerate Five-Gauss First Barnes Formula
(`Paper 5` Theorem 1.1(2)), 3D Simplex `Δ_4` Lebesgue `intervalIntegral` Calculus Bounds
(`Paper 4` Theorem 1.2(3)(b)), General `δ_{00}` Fourth-Trace & Pythagorean Cherry-Dispersion Bridge
(`Paper 6` Theorem 1.2(1)), Two-Super-`Y` Negative `U`-Rough Triprime Law (`Paper 7` Theorem 1.4(vii)),
and Global-Optimum `η = 5 / 32` (`10874 / 10000 < k23Eta532RatCert 10 28 80`) De-Opaqued Binary
Goldbach Reduction
Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders, zero `opaque`, and zero `native_decide`:
  1. Complete `Paper 5` Theorem 1.1(2) over any finite field `F`:
       `ff_gauss_mul_inv_eq_sign_card` (`τ_ψ(η) τ_ψ(η⁻¹) = η(-1) |F|`),
       `ff_gauss_norm_sq_eq_card` (`τ_ψ(η) τ_{ψ(-·)}(η⁻¹) = |F|`),
       `ff_gauss_mul_gauss_eq_jacobi_mul_gauss` (`τ_ψ(χ₁) τ_ψ(χ₂) = J(χ₁, χ₂) τ_ψ(χ₁ χ₂)`),
       `ff_first_barnes_nondegenerate_five_gauss` (5-Gauss-sum Barnes evaluation), and
       `ff_first_barnes_weil_norm_sq_identity` (`B_ψ(A, B) * B_{ψ(-·)}(A⁻¹, B⁻¹) = |F|^3`).
  2. 3D Simplex `Δ_4` Lebesgue `intervalIntegral` Calculus Bounds (`Paper 4` Theorem 1.2(3)(b)):
       `intervalIntegral_sub_right_sq_eq_third_cube` (`∫ u in a..b, (b - u)^2 = (b - a)^3 / 3`
       proved algebraically without `FundThmCalculus`), `inner_integral_3d_inv_prod_sum_le`,
       `pointwise_c4_simplex_integrand_le_inv_box`, and `intervalIntegral_3d_diagonal_tetrahedron_le`
       (`≤ (U - a)^3 / (6 * a^3 * V4)` on diagonal tetrahedra `{a ≤ u1 ≤ u2 ≤ u3 ≤ U}`).
  3. `Paper 6` Theorem 1.2(1) General `δ_{00}` Fourth-Trace & Pythagorean Cherry Dispersion:
       `pythagorean_cherry_residual_norm_sq` (`‖A v₀ - (u₀ᵀ A v₀) u₀‖₂² = ‖A v₀‖₂² - (u₀ᵀ A v₀)²`),
       `rank1_shifted_fourth_trace_general_d00_identity`, and
       `fourth_trace_lower_bound_of_cherry_dispersion`.
  4. `Paper 7` Theorem 1.4(vii) Finite-`(α_U, δ)` Negative `U`-Rough Triprime Stratum:
       `K_UV_two_super_Y_triprime_neg` (`K_UV U V Y (q1 * q2 * q3) = -log q1 < 0` on
       `1 ≤ U < q1 ≤ V ≤ Y < q2 < q3`) and concrete witness `K_UV 2 12 18 1311 = -log 3`.
  5. Global-Optimum `η = 5 / 32` (`s_0 = 16 / 5`, `Ω(n_1) ≤ 6`) Pure-Kernel `10874 / 10000`
     Certificate & De-Opaqued End-to-End `Mathlib` Binary Goldbach Reduction:
       `ceilFiveThirtySecondsPow`, `cardFactors_le_six_of_pow5_le_pow32`,
       `siftedRoughSet_card_partition_eta532`, `ten_thousand_874_lt_k23Eta532RatCert_10_28_80`,
       and `zfc_binary_goldbach_large_even_of_eta532_K23_le_10874_div_10000` (discharging
       Hardy-Littlewood scale positivity directly via `hlPrimeScale_pos` with zero `hl_pos` field).
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral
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
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert
import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert
import GoldbachZfcReduction.TopShellFareyGapDichotomyAndBoundaryCalculus
import GoldbachZfcReduction.PeerReviewRepairsAndBarnesIdentity

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Part 1: Gauss Reflection, Gauss-Jacobi, & Non-Degenerate 5-Gauss Barnes Formula (`Paper 5` Thm 1.1(2)) -/

/-- For any finite field `F`, `|Fˣ| + 1 = |F|`. -/
lemma card_units_add_one_eq_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card Fˣ + 1 = Fintype.card F := by
  have herase : ((Finset.univ : Finset F).erase 0).card + 1 = (Finset.univ : Finset F).card :=
    Finset.card_erase_add_one (Finset.mem_univ (0 : F))
  have hbij : (Finset.univ : Finset Fˣ).card = ((Finset.univ : Finset F).erase 0).card := by
    refine Finset.card_bij (fun (u : Fˣ) _ => (u : F)) ?_ ?_ ?_
    · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u1 _ u2 _ h; exact Units.ext h
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      exact ⟨Units.mk0 a ha0, Finset.mem_univ _, rfl⟩
  simpa only [Finset.card_univ, ← hbij] using herase

/-- Every multiplicative character satisfies `(χ (-1))^2 = 1`. -/
lemma char_neg_one_sq_eq_one {F K : Type*} [Field F] [Field K] (χ : Fˣ →* K) :
    (χ (-1)) ^ 2 = 1 := by
  have hneg : (-1 : Fˣ) * (-1 : Fˣ) = 1 := by ext; simp
  calc (χ (-1)) ^ 2
      = χ (-1) * χ (-1) := sq _
    _ = χ ((-1 : Fˣ) * (-1 : Fˣ)) := (map_mul χ (-1) (-1)).symm
    _ = 1 := by rw [hneg, map_one]

/-- Orthogonality of a non-trivial additive character `ψ : F → K`: `∑ z : F, ψ z = 0`. -/
lemma sum_field_add_char_eq_zero {F K : Type*} [Field F] [Fintype F] [Field K]
    {ψ : F → K} (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (hψ_nontriv : ∃ a₀ : F, ψ a₀ ≠ 1) :
    (∑ z : F, ψ z) = 0 := by
  rcases hψ_nontriv with ⟨a₀, ha₀⟩
  have hshift : (∑ z : F, ψ z) = ψ a₀ * (∑ z : F, ψ z) := by
    calc (∑ z : F, ψ z)
        = ∑ z : F, ψ (a₀ + z) := by
            symm
            exact Fintype.sum_equiv (Equiv.addLeft a₀) _ _ (fun _ => rfl)
      _ = ∑ z : F, ψ a₀ * ψ z :=
            Finset.sum_congr rfl (fun z _ => hψ_add a₀ z)
      _ = ψ a₀ * (∑ z : F, ψ z) := by rw [← Finset.mul_sum]
  have hzero : (ψ a₀ - 1) * (∑ z : F, ψ z) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exfalso; exact ha₀ (sub_eq_zero.mp h1)
  · exact h2

/-- Trivial multiplicative Gauss sum of a non-trivial additive character: `τ_ψ(1) = -1`. -/
lemma ffGaussSum_one_eq_neg_one {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (hψ_nontriv : ∃ a₀ : F, ψ a₀ ≠ 1) :
    ffGaussSum ψ 1 = -1 := by
  have hfull : (∑ z : F, ψ z) = 0 := sum_field_add_char_eq_zero hψ_add hψ_nontriv
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset F) ψ (Finset.mem_univ (0 : F))
  rw [hfull, hψ0] at hsplit
  have hbij : ffGaussSum ψ 1 = ∑ z ∈ (Finset.univ : Finset F).erase 0, ψ z := by
    unfold ffGaussSum
    refine Finset.sum_bij (fun (u : Fˣ) _ => (u : F)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u1 _ u2 _ h; exact Units.ext h
    · intro a ha
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      exact ⟨Units.mk0 a ha0, Finset.mem_univ _, rfl⟩
    · intro u _; simp
  rw [hbij]
  exact eq_neg_of_add_eq_zero_right hsplit

/-- Product of two Gauss sums expressed as a `u`-sum over shifted Gauss sums `G_ψ(χ₁ * χ₂, u + 1)`. -/
lemma ffGaussSum_mul_eq_sum_shifted {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (χ₁ χ₂ : Fˣ →* K) :
    ffGaussSum ψ χ₁ * ffGaussSum ψ χ₂ =
      ∑ u : Fˣ, χ₁ u * ffShiftedGauss ψ (χ₁ * χ₂) ((u : F) + 1) := by
  unfold ffGaussSum
  rw [Finset.sum_mul]
  trans (∑ y : Fˣ, ∑ x : Fˣ, χ₁ x * χ₂ y * ψ ((x : F) + (y : F)))
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [hψ_add]; ring
  trans (∑ y : Fˣ, ∑ u : Fˣ, χ₁ u * ((χ₁ * χ₂) y * ψ (((u : F) + 1) * (y : F))))
  · apply Finset.sum_congr rfl; intro y _
    refine (Fintype.sum_equiv (Equiv.mulRight y) _ _ ?_).symm
    intro u
    have hu_val : ((Equiv.mulRight y u : Fˣ) : F) = (u : F) * (y : F) := rfl
    have hmul : Equiv.mulRight y u = u * y := rfl
    have hlin : (u : F) * (y : F) + (y : F) = ((u : F) + 1) * (y : F) := by ring
    rw [hu_val, hmul, hlin, map_mul, MonoidHom.mul_apply]
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.mul_sum]
    rfl

/-- Finite-Field Gauss Reflection Identity (`Paper 5` Theorem 1.1(2) Step 3):
    For any non-trivial multiplicative character `η ≠ 1` and non-trivial additive character `ψ`,
      `τ_ψ(η) * τ_ψ(η⁻¹) = η(-1) * |F|`. -/
theorem ff_gauss_mul_inv_eq_sign_card
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (hψ_nontriv : ∃ a₀ : F, ψ a₀ ≠ 1)
    {η : Fˣ →* K} (hη : η ≠ 1) :
    ffGaussSum ψ η * ffGaussSum ψ (ffCharInv η) = η (-1) * (Fintype.card F : K) := by
  classical
  rw [ffGaussSum_mul_eq_sum_shifted hψ_add η (ffCharInv η), mul_ffCharInv_self η]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset Fˣ)
    (fun u : Fˣ => η u * ffShiftedGauss ψ 1 ((u : F) + 1))
    (Finset.mem_univ (-1 : Fˣ))
  rw [← hsplit]
  have hneg1 : (((-1 : Fˣ) : F) + 1) = 0 := by simp
  have ht0 : η (-1) * ffShiftedGauss ψ 1 (((-1 : Fˣ) : F) + 1) =
      η (-1) * (Fintype.card Fˣ : K) := by
    rw [hneg1, ffShiftedGauss_zero hψ0 1, if_pos rfl]
  have hg1 : ffGaussSum ψ 1 = -1 := ffGaussSum_one_eq_neg_one hψ0 hψ_add hψ_nontriv
  have htRest :
      (∑ u ∈ (Finset.univ : Finset Fˣ).erase (-1),
        η u * ffShiftedGauss ψ 1 ((u : F) + 1)) = η (-1) := by
    have hcongr :
        (∑ u ∈ (Finset.univ : Finset Fˣ).erase (-1),
          η u * ffShiftedGauss ψ 1 ((u : F) + 1)) =
        ∑ u ∈ (Finset.univ : Finset Fˣ).erase (-1), -(η u) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hne : u ≠ -1 := (Finset.mem_erase.mp hu).1
      have hw : (u : F) + 1 ≠ 0 := by
        intro h0
        apply hne
        ext
        have : (u : F) = -1 := eq_neg_of_add_eq_zero_left h0
        simpa using this
      rw [ffShiftedGauss_ne_zero ψ 1 hw, hg1]
      unfold ffEvalChar
      rw [dif_neg hw]
      change η u * (1 * (-1)) = -(η u)
      ring
    rw [hcongr, Finset.sum_neg_distrib]
    have herase_eta := Finset.add_sum_erase (Finset.univ : Finset Fˣ) η (Finset.mem_univ (-1 : Fˣ))
    have hzero_eta : (∑ u : Fˣ, η u) = 0 := by
      rw [sum_units_char_eq_ite η, if_neg hη]
    rw [hzero_eta] at herase_eta
    have hsum_er : (∑ u ∈ (Finset.univ : Finset Fˣ).erase (-1), η u) = -(η (-1)) :=
      eq_neg_of_add_eq_zero_right herase_eta
    rw [hsum_er, neg_neg]
  dsimp only []
  rw [ht0, htRest]
  have hcardK : (Fintype.card Fˣ : K) + 1 = (Fintype.card F : K) := by
    rw [← Nat.cast_one, ← Nat.cast_add, card_units_add_one_eq_card F]
  calc η (-1) * (Fintype.card Fˣ : K) + η (-1)
      = η (-1) * ((Fintype.card Fˣ : K) + 1) := by ring
    _ = η (-1) * (Fintype.card F : K) := by rw [hcardK]

/-- Dual-additive Gauss sum identity `τ_{ψ(-·)}(η⁻¹) = η(-1) * τ_ψ(η⁻¹)` and exact Weil modulus
    squared `τ_ψ(η) * τ_{ψ(-·)}(η⁻¹) = |F|` for every `η ≠ 1`. -/
theorem ff_gauss_norm_sq_eq_card
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (hψ_nontriv : ∃ a₀ : F, ψ a₀ ≠ 1)
    {η : Fˣ →* K} (hη : η ≠ 1) :
    ffGaussSum ψ η * ffGaussSum (fun a => ψ (-a)) (ffCharInv η) = (Fintype.card F : K) := by
  have hdual : ffGaussSum (fun a => ψ (-a)) (ffCharInv η) =
      η (-1) * ffGaussSum ψ (ffCharInv η) := by
    unfold ffGaussSum
    calc (∑ x : Fˣ, ffCharInv η x * ψ (-(x : F)))
        = ∑ z : Fˣ, ffCharInv η ((-1 : Fˣ) * z) * ψ (-(((-1 : Fˣ) * z : Fˣ) : F)) := by
            symm
            exact Fintype.sum_equiv (Equiv.mulLeft (-1 : Fˣ)) _ _ (fun _ => rfl)
      _ = ∑ z : Fˣ, η (-1) * (ffCharInv η z * ψ (z : F)) := by
            apply Finset.sum_congr rfl; intro z _
            have hinv_neg : (-1 : Fˣ)⁻¹ = (-1 : Fˣ) := by ext; simp
            have hval : -(((-1 : Fˣ) * z : Fˣ) : F) = (z : F) := by simp
            rw [map_mul, ffCharInv_apply, hinv_neg, hval, mul_assoc]
      _ = η (-1) * (∑ z : Fˣ, ffCharInv η z * ψ (z : F)) := by rw [← Finset.mul_sum]
  rw [hdual]
  calc ffGaussSum ψ η * (η (-1) * ffGaussSum ψ (ffCharInv η))
      = η (-1) * (ffGaussSum ψ η * ffGaussSum ψ (ffCharInv η)) := by ring
    _ = (η (-1)) ^ 2 * (Fintype.card F : K) := by
          rw [ff_gauss_mul_inv_eq_sign_card hψ0 hψ_add hψ_nontriv hη]; ring
    _ = (Fintype.card F : K) := by rw [char_neg_one_sq_eq_one η, one_mul]

/-- Non-vanishing of every non-trivial Gauss sum when `(|F| : K) ≠ 0`. -/
lemma ff_gauss_ne_zero_of_ne_one
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (hψ_nontriv : ∃ a₀ : F, ψ a₀ ≠ 1) (hcardF : (Fintype.card F : K) ≠ 0)
    {η : Fˣ →* K} (hη : η ≠ 1) :
    ffGaussSum ψ η ≠ 0 := by
  intro h0
  have href := ff_gauss_norm_sq_eq_card hψ0 hψ_add hψ_nontriv hη
  rw [h0, zero_mul] at href
  exact hcardF href.symm

/-- Classical Finite-Field Gauss-Jacobi Identity (`Paper 5` Theorem 1.1(2) Step 3):
    Whenever `χ₁ * χ₂ ≠ 1`, `τ_ψ(χ₁) * τ_ψ(χ₂) = J(χ₁, χ₂) * τ_ψ(χ₁ * χ₂)`. -/
theorem ff_gauss_mul_gauss_eq_jacobi_mul_gauss
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    {χ₁ χ₂ : Fˣ →* K} (h12 : χ₁ * χ₂ ≠ 1) :
    ffGaussSum ψ χ₁ * ffGaussSum ψ χ₂ =
      ffJacobiSum χ₁ χ₂ * ffGaussSum ψ (χ₁ * χ₂) := by
  classical
  rw [ffGaussSum_mul_eq_sum_shifted hψ_add χ₁ χ₂]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset Fˣ)
    (fun u : Fˣ => χ₁ u * ffShiftedGauss ψ (χ₁ * χ₂) ((u : F) + 1))
    (Finset.mem_univ (-1 : Fˣ))
  rw [← hsplit]
  have hneg1 : (((-1 : Fˣ) : F) + 1) = 0 := by simp
  have ht0 : χ₁ (-1) * ffShiftedGauss ψ (χ₁ * χ₂) (((-1 : Fˣ) : F) + 1) = 0 := by
    rw [hneg1, ffShiftedGauss_zero hψ0 (χ₁ * χ₂), if_neg h12, mul_zero]
  dsimp only []
  rw [ht0, zero_add]
  unfold ffJacobiSum
  rw [Finset.sum_mul]
  refine Finset.sum_bij (fun (u : Fˣ) _ => (u : F) * ((u : F) + 1)⁻¹) ?_ ?_ ?_ ?_
  · intro u hu
    have hne : u ≠ -1 := (Finset.mem_erase.mp hu).1
    have hw : (u : F) + 1 ≠ 0 := by
      intro h0; apply hne; ext
      have : (u : F) = -1 := eq_neg_of_add_eq_zero_left h0
      simpa using this
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mul_ne_zero u.ne_zero (inv_ne_zero hw), ?_⟩
    intro hv1
    have h1sub : 1 - (u : F) * ((u : F) + 1)⁻¹ = ((u : F) + 1)⁻¹ := by
      field_simp [hw]
    have h0 : (1 : F) - (u : F) * ((u : F) + 1)⁻¹ = 0 := sub_eq_zero.mpr hv1.symm
    rw [h1sub] at h0
    exact inv_ne_zero hw h0
  · intro u1 hu1 u2 hu2 heq
    have hw1 : (u1 : F) + 1 ≠ 0 := by
      intro h0; apply (Finset.mem_erase.mp hu1).1; ext
      have : (u1 : F) = -1 := eq_neg_of_add_eq_zero_left h0
      simpa using this
    have hw2 : (u2 : F) + 1 ≠ 0 := by
      intro h0; apply (Finset.mem_erase.mp hu2).1; ext
      have : (u2 : F) = -1 := eq_neg_of_add_eq_zero_left h0
      simpa using this
    dsimp only [] at heq
    have h1 : 1 - (u1 : F) * ((u1 : F) + 1)⁻¹ = ((u1 : F) + 1)⁻¹ := by field_simp [hw1]
    have h2 : 1 - (u2 : F) * ((u2 : F) + 1)⁻¹ = ((u2 : F) + 1)⁻¹ := by field_simp [hw2]
    have hinv_eq : ((u1 : F) + 1)⁻¹ = ((u2 : F) + 1)⁻¹ := by rw [← h1, ← h2, heq]
    have hadd_eq : (u1 : F) + 1 = (u2 : F) + 1 := inv_inj.mp hinv_eq
    exact Units.ext (add_right_cancel hadd_eq)
  · intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hv0, hv1⟩
    have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
    let u : Fˣ := Units.mk0 (v * (1 - v)⁻¹) (mul_ne_zero hv0 (inv_ne_zero h1v))
    have hu_add : (u : F) + 1 = (1 - v)⁻¹ := by
      change v * (1 - v)⁻¹ + 1 = (1 - v)⁻¹
      field_simp [h1v]
    refine ⟨u, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro hu_neg1
      have h0 : (u : F) + 1 = 0 := by
        have : (u : F) = -1 := by simpa using congrArg Units.val hu_neg1
        rw [this]; ring
      rw [hu_add] at h0
      exact inv_ne_zero h1v h0
    · dsimp only []
      rw [hu_add, inv_inv]
      change (v * (1 - v)⁻¹) * (1 - v) = v
      field_simp [h1v]
  · intro u hu
    have hne : u ≠ -1 := (Finset.mem_erase.mp hu).1
    have hw : (u : F) + 1 ≠ 0 := by
      intro h0; apply hne; ext
      have : (u : F) = -1 := eq_neg_of_add_eq_zero_left h0
      simpa using this
    rw [ffShiftedGauss_ne_zero ψ (χ₁ * χ₂) hw]
    let wu : Fˣ := Units.mk0 ((u : F) + 1) hw
    have hwu_inv_val : ((wu⁻¹ : Fˣ) : F) = ((u : F) + 1)⁻¹ := rfl
    have hv_val : ((u * wu⁻¹ : Fˣ) : F) = (u : F) * ((u : F) + 1)⁻¹ := rfl
    have h1v_val : 1 - (u : F) * ((u : F) + 1)⁻¹ = ((wu⁻¹ : Fˣ) : F) := by
      rw [hwu_inv_val]; field_simp [hw]
    have hev1 : ffEvalChar χ₁ ((u : F) * ((u : F) + 1)⁻¹) = χ₁ u * χ₁ wu⁻¹ := by
      rw [← hv_val, ffEvalChar_unit, map_mul]
    have hev2 : ffEvalChar χ₂ (1 - (u : F) * ((u : F) + 1)⁻¹) = χ₂ wu⁻¹ := by
      rw [h1v_val, ffEvalChar_unit]
    have hevW : ffEvalChar (ffCharInv (χ₁ * χ₂)) ((u : F) + 1) = (χ₁ * χ₂) wu⁻¹ := by
      have : ((u : F) + 1) = (wu : F) := rfl
      rw [this, ffEvalChar_unit, ffCharInv_apply]
    rw [hev1, hev2, hevW, MonoidHom.mul_apply]
    ring

/-- Non-Degenerate Five-Gauss-Sum First Barnes Formula (`Paper 5` Theorem 1.1(2), eq. `(122)`):
    Whenever `A1 * A2 * B1 * B2 ≠ 1` and `A_i * B_j ≠ 1` for all `i, j ∈ {1, 2}`,
      `|Fˣ|⁻¹ * ∑_{χ ∈ X_F} τ_ψ(A1 χ) τ_ψ(A2 χ) τ_ψ(B1 χ⁻¹) τ_ψ(B2 χ⁻¹)
        = τ_ψ(A1 B1) τ_ψ(A1 B2) τ_ψ(A2 B1) τ_ψ(A2 B2) / τ_ψ(A1 A2 B1 B2)`. -/
theorem ff_first_barnes_nondegenerate_five_gauss
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    (ψ : F → K) (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (hψ_nontriv : ∃ a₀ : F, ψ a₀ ≠ 1)
    (X_F : Finset (Fˣ →* K))
    (horth : ∀ g : Fˣ, (∑ χ ∈ X_F, χ g) =
      if g = 1 then (Fintype.card Fˣ : K) else 0)
    (hcard : (Fintype.card Fˣ : K) ≠ 0)
    (hcardF : (Fintype.card F : K) ≠ 0)
    (A1 A2 B1 B2 : Fˣ →* K)
    (h11 : A1 * B1 ≠ 1) (_h12 : A1 * B2 ≠ 1) (h21 : A2 * B1 ≠ 1) (_h22 : A2 * B2 ≠ 1)
    (hprod : A1 * A2 * B1 * B2 ≠ 1) :
    (Fintype.card Fˣ : K)⁻¹ *
      (∑ χ ∈ X_F,
        ffGaussSum ψ (A1 * χ) * ffGaussSum ψ (A2 * χ) *
        ffGaussSum ψ (B1 * ffCharInv χ) * ffGaussSum ψ (B2 * ffCharInv χ)) =
    (ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A1 * B2) *
      ffGaussSum ψ (A2 * B1) * ffGaussSum ψ (A2 * B2)) /
      ffGaussSum ψ (A1 * A2 * B1 * B2) := by
  classical
  have huniv := ff_first_barnes_universal_identity ψ hψ0 hψ_add X_F horth hcard A1 A2 B1 B2
  have hnot_both : ¬ (A1 * B1 = 1 ∧ A2 * B2 = 1) := fun h => h11 h.1
  rw [if_neg hnot_both, add_zero] at huniv
  rw [huniv]
  let P : Fˣ →* K := A1 * A2 * B1 * B2
  let Q : Fˣ →* K := A2 * B1
  have hPQ_eq : (A1 * B2) * ffCharInv P = ffCharInv Q := by
    ext x
    simp only [P, Q, MonoidHom.mul_apply, ffCharInv_apply]
    have hxx : x * x⁻¹ = 1 := by group
    have hA1 : A1 x * A1 x⁻¹ = 1 := by rw [← map_mul, hxx, map_one]
    have hB2 : B2 x * B2 x⁻¹ = 1 := by rw [← map_mul, hxx, map_one]
    calc (A1 x * B2 x) * (A1 x⁻¹ * A2 x⁻¹ * B1 x⁻¹ * B2 x⁻¹)
        = (A1 x * A1 x⁻¹) * (B2 x * B2 x⁻¹) * (A2 x⁻¹ * B1 x⁻¹) := by ring
      _ = A2 x⁻¹ * B1 x⁻¹ := by rw [hA1, hB2]; ring
  have hQinv_ne : ffCharInv Q ≠ 1 := by
    intro h1
    apply h21
    ext x
    have hx : ffCharInv Q x⁻¹ = 1 := by rw [h1]; rfl
    simpa [ffCharInv_apply] using hx
  have hprod_ne : (A1 * B2) * ffCharInv P ≠ 1 := by rw [hPQ_eq]; exact hQinv_ne
  have hGJ := ff_gauss_mul_gauss_eq_jacobi_mul_gauss (ψ := ψ) hψ0 hψ_add hprod_ne
  rw [hPQ_eq] at hGJ
  have hrefP := ff_gauss_mul_inv_eq_sign_card hψ0 hψ_add hψ_nontriv (η := P) hprod
  have hrefQ := ff_gauss_mul_inv_eq_sign_card hψ0 hψ_add hψ_nontriv (η := Q) h21
  have hGP_ne : ffGaussSum ψ P ≠ 0 :=
    ff_gauss_ne_zero_of_ne_one hψ0 hψ_add hψ_nontriv hcardF hprod
  have hGQinv_ne : ffGaussSum ψ (ffCharInv Q) ≠ 0 :=
    ff_gauss_ne_zero_of_ne_one hψ0 hψ_add hψ_nontriv hcardF hQinv_ne
  have hsign_eq : (A1 * B2) (-1) * P (-1) = Q (-1) := by
    simp only [P, Q, MonoidHom.mul_apply]
    have hA1sq := char_neg_one_sq_eq_one A1
    have hB2sq := char_neg_one_sq_eq_one B2
    calc (A1 (-1) * B2 (-1)) * (A1 (-1) * A2 (-1) * B1 (-1) * B2 (-1))
        = (A1 (-1)) ^ 2 * (B2 (-1)) ^ 2 * (A2 (-1) * B1 (-1)) := by ring
      _ = A2 (-1) * B1 (-1) := by rw [hA1sq, hB2sq]; ring
  have hJ_eval :
      (A1 * B2) (-1) * ffJacobiSum (A1 * B2) (ffCharInv P) =
        (ffGaussSum ψ (A1 * B2) * ffGaussSum ψ Q) / ffGaussSum ψ P := by
    apply eq_div_of_mul_eq hGP_ne
    apply mul_right_cancel₀ hGQinv_ne
    calc ((A1 * B2) (-1) * ffJacobiSum (A1 * B2) (ffCharInv P) * ffGaussSum ψ P) *
            ffGaussSum ψ (ffCharInv Q)
        = (A1 * B2) (-1) * (ffJacobiSum (A1 * B2) (ffCharInv P) * ffGaussSum ψ (ffCharInv Q)) *
            ffGaussSum ψ P := by ring
      _ = (A1 * B2) (-1) * (ffGaussSum ψ (A1 * B2) * ffGaussSum ψ (ffCharInv P)) *
            ffGaussSum ψ P := by rw [← hGJ]
      _ = ffGaussSum ψ (A1 * B2) * ((A1 * B2) (-1) *
            (ffGaussSum ψ P * ffGaussSum ψ (ffCharInv P))) := by ring
      _ = ffGaussSum ψ (A1 * B2) * ((A1 * B2) (-1) * P (-1) * (Fintype.card F : K)) := by
            rw [hrefP]; ring
      _ = ffGaussSum ψ (A1 * B2) * (Q (-1) * (Fintype.card F : K)) := by rw [hsign_eq]
      _ = ffGaussSum ψ (A1 * B2) * (ffGaussSum ψ Q * ffGaussSum ψ (ffCharInv Q)) := by rw [← hrefQ]
      _ = (ffGaussSum ψ (A1 * B2) * ffGaussSum ψ Q) * ffGaussSum ψ (ffCharInv Q) := by ring
  calc (A1 * B2) (-1) *
        (ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A2 * B2) *
          ffJacobiSum (A1 * B2) (ffCharInv P))
      = ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A2 * B2) *
          ((A1 * B2) (-1) * ffJacobiSum (A1 * B2) (ffCharInv P)) := by ring
    _ = ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A2 * B2) *
          ((ffGaussSum ψ (A1 * B2) * ffGaussSum ψ Q) / ffGaussSum ψ P) := by rw [hJ_eval]
    _ = (ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A1 * B2) *
          ffGaussSum ψ Q * ffGaussSum ψ (A2 * B2)) / ffGaussSum ψ P := by
          field_simp [hGP_ne]; ring

/-- Exact Weil Norm-Squared Identity for the Non-Degenerate First Barnes Kernel (`Paper 5` Thm 1.1(2)):
    Pairing the 5-Gauss Barnes value with its dual-additive inverse-character conjugate gives
    `B_ψ(A, B) * B_{ψ(-·)}(A⁻¹, B⁻¹) = |F|^3` unconditionally (equivalently `||F|⁻² B_F|² = |F|⁻¹`). -/
theorem ff_first_barnes_weil_norm_sq_identity
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {ψ : F → K} (hψ0 : ψ 0 = 1) (hψ_add : ∀ a b : F, ψ (a + b) = ψ a * ψ b)
    (hψ_nontriv : ∃ a₀ : F, ψ a₀ ≠ 1) (hcardF : (Fintype.card F : K) ≠ 0)
    {A1 A2 B1 B2 : Fˣ →* K}
    (h11 : A1 * B1 ≠ 1) (h12 : A1 * B2 ≠ 1) (h21 : A2 * B1 ≠ 1) (h22 : A2 * B2 ≠ 1)
    (hprod : A1 * A2 * B1 * B2 ≠ 1) :
    ((ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A1 * B2) *
        ffGaussSum ψ (A2 * B1) * ffGaussSum ψ (A2 * B2)) /
        ffGaussSum ψ (A1 * A2 * B1 * B2)) *
    ((ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * B1)) *
        ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * B2)) *
        ffGaussSum (fun a => ψ (-a)) (ffCharInv (A2 * B1)) *
        ffGaussSum (fun a => ψ (-a)) (ffCharInv (A2 * B2))) /
        ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * A2 * B1 * B2))) =
    (Fintype.card F : K) ^ 3 := by
  have r11 := ff_gauss_norm_sq_eq_card hψ0 hψ_add hψ_nontriv h11
  have r12 := ff_gauss_norm_sq_eq_card hψ0 hψ_add hψ_nontriv h12
  have r21 := ff_gauss_norm_sq_eq_card hψ0 hψ_add hψ_nontriv h21
  have r22 := ff_gauss_norm_sq_eq_card hψ0 hψ_add hψ_nontriv h22
  have rP := ff_gauss_norm_sq_eq_card hψ0 hψ_add hψ_nontriv hprod
  have hden_ne :
      ffGaussSum ψ (A1 * A2 * B1 * B2) *
        ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * A2 * B1 * B2)) ≠ 0 := by
    rw [rP]; exact hcardF
  rw [div_mul_div_comm, div_eq_iff hden_ne]
  calc (ffGaussSum ψ (A1 * B1) * ffGaussSum ψ (A1 * B2) *
          ffGaussSum ψ (A2 * B1) * ffGaussSum ψ (A2 * B2)) *
        (ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * B1)) *
          ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * B2)) *
          ffGaussSum (fun a => ψ (-a)) (ffCharInv (A2 * B1)) *
          ffGaussSum (fun a => ψ (-a)) (ffCharInv (A2 * B2)))
      = (ffGaussSum ψ (A1 * B1) * ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * B1))) *
        (ffGaussSum ψ (A1 * B2) * ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * B2))) *
        (ffGaussSum ψ (A2 * B1) * ffGaussSum (fun a => ψ (-a)) (ffCharInv (A2 * B1))) *
        (ffGaussSum ψ (A2 * B2) * ffGaussSum (fun a => ψ (-a)) (ffCharInv (A2 * B2))) := by ring
    _ = (Fintype.card F : K) ^ 3 * (Fintype.card F : K) := by rw [r11, r12, r21, r22]; ring
    _ = (Fintype.card F : K) ^ 3 *
          (ffGaussSum ψ (A1 * A2 * B1 * B2) *
            ffGaussSum (fun a => ψ (-a)) (ffCharInv (A1 * A2 * B1 * B2))) := by rw [rP]

/-! ### Part 2: 3D Simplex `Δ_4` Lebesgue `intervalIntegral` Calculus Bounds (`Paper 4` Thm 1.2(3)(b)) -/

/-- Archimedes' quadrature `∫ x in 0..L, x^2 = L^3 / 3` proved purely by dyadic scaling and
    midpoint translation of `intervalIntegral` without `FundThmCalculus`. -/
lemma intervalIntegral_zero_sq_eq_third_cube (L : Real) :
    (∫ x in (0 : Real)..L, x ^ 2) = L ^ 3 / 3 := by
  let h : Real := L / 2
  have h2h : 2 * h = L := by dsimp [h]; ring
  have hh_add : h + h = L := by dsimp [h]; ring
  have hscale : (∫ x in (0 : Real)..L, x ^ 2) = 8 * (∫ x in (0 : Real)..h, x ^ 2) := by
    have hs := intervalIntegral.smul_integral_comp_mul_left
      (f := fun x : Real => x ^ 2) (a := (0 : Real)) (b := h) (2 : Real)
    have hlo : (2 : Real) * 0 = 0 := by ring
    have hfun : (fun x : Real => (2 * x) ^ 2) = (fun x : Real => (4 : Real) * x ^ 2) := by
      funext x; ring
    rw [hlo, h2h, hfun, intervalIntegral.integral_const_mul, smul_eq_mul] at hs
    linarith
  have hi1 : IntervalIntegrable (fun x : Real => x ^ 2) MeasureTheory.volume 0 h :=
    (continuous_id.pow 2).intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun x : Real => x ^ 2) MeasureTheory.volume h L :=
    (continuous_id.pow 2).intervalIntegrable h L
  have hadj := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hshift : (∫ x in h..L, x ^ 2) = (∫ x in (0 : Real)..h, x ^ 2) + 2 * h ^ 3 := by
    have htr := intervalIntegral.integral_comp_add_right
      (f := fun x : Real => x ^ 2) (a := (0 : Real)) (b := h) h
    have h0h : (0 : Real) + h = h := by ring
    rw [h0h, hh_add] at htr
    rw [← htr]
    have hexp : (fun x : Real => (x + h) ^ 2) =
        (fun x : Real => x ^ 2 + ((2 * h) * (x - 0) + h ^ 2)) := by
      funext x; ring
    have hg1 : IntervalIntegrable (fun x : Real => x ^ 2) MeasureTheory.volume 0 h := hi1
    have hg2a : IntervalIntegrable (fun x : Real => (2 * h) * (x - 0)) MeasureTheory.volume 0 h :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 h
    have hg2b : IntervalIntegrable (fun _ : Real => h ^ 2) MeasureTheory.volume 0 h :=
      continuous_const.intervalIntegrable 0 h
    rw [hexp, intervalIntegral.integral_add hg1 (hg2a.add hg2b),
        intervalIntegral.integral_add hg2a hg2b,
        intervalIntegral.integral_const_mul,
        intervalIntegral_sub_left_eq_half_sq,
        intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hLcube : L ^ 3 = 8 * h ^ 3 := by dsimp [h]; ring
  linarith

/-- Exact Lebesgue identity `∫ u in a..b, (b - u)^2 = (b - a)^3 / 3`. -/
lemma intervalIntegral_sub_right_sq_eq_third_cube (a b : Real) :
    (∫ u in a..b, (b - u) ^ 2) = (b - a) ^ 3 / 3 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun x : Real => x ^ 2) (a := a) (b := b) b
  have hbb : b - b = 0 := by ring
  rw [hbb] at hcomp
  rw [hcomp, intervalIntegral_zero_sq_eq_third_cube (b - a)]

/-- Pointwise 3D inner `intervalIntegral` upper bound on `[a1, b1] × [a2, b2] × [a3, b3]`
    (`b1 + b2 + b3 < 1`): for every `u1 ∈ [a1, b1]` and `u2 ∈ [a2, b2]`, integrating
    `1 / (u1 * u2 * u3 * (1 - u1 - u2 - u3))` over `u3 ∈ a3..b3` is bounded by the two-endpoint
    secant average in `u3`. -/
theorem inner_integral_3d_inv_prod_sum_le {a1 b1 a2 b2 a3 b3 u1 u2 : Real}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (hab3 : a3 ≤ b3)
    (hsum : b1 + b2 + b3 < 1)
    (hu1 : u1 ∈ Set.Icc a1 b1) (hu2 : u2 ∈ Set.Icc a2 b2) :
    (∫ u3 in a3..b3, (1 : Real) / (u1 * u2 * u3 * (1 - u1 - u2 - u3))) ≤
      ((b3 - a3) / 2) *
        ((1 : Real) / (u1 * u2 * a3 * (1 - u1 - u2 - a3)) +
          (1 : Real) / (u1 * u2 * b3 * (1 - u1 - u2 - b3))) := by
  have hu1_pos : 0 < u1 := lt_of_lt_of_le ha1 hu1.1
  have hu2_pos : 0 < u2 := lt_of_lt_of_le ha2 hu2.1
  have hb3C : b3 < 1 - u1 - u2 := by linarith [hu1.2, hu2.2, hsum]
  have hrew :
      (fun u3 : Real => (1 : Real) / (u1 * u2 * u3 * (1 - u1 - u2 - u3))) =
        (fun u3 : Real =>
          ((1 : Real) / (u1 * u2)) * ((1 : Real) / (u3 * ((1 - u1 - u2) - u3)))) := by
    funext u3
    rw [one_div_mul_one_div]
    have : (u1 * u2) * (u3 * (1 - u1 - u2 - u3)) = u1 * u2 * u3 * (1 - u1 - u2 - u3) := by ring
    rw [this]
  rw [hrew, intervalIntegral.integral_const_mul]
  have h1d := intervalIntegral_inv_prod_sum_le_trapezoid ha3 hab3 hb3C
  have hinv_nn : 0 ≤ (1 : Real) / (u1 * u2) :=
    div_nonneg zero_le_one (le_of_lt (mul_pos hu1_pos hu2_pos))
  have hmul := mul_le_mul_of_nonneg_left h1d hinv_nn
  have h1 : ((1 : Real) / (u1 * u2)) * ((1 : Real) / (a3 * ((1 - u1 - u2) - a3))) =
      (1 : Real) / (u1 * u2 * a3 * (1 - u1 - u2 - a3)) := by
    rw [one_div_mul_one_div]
    have : (u1 * u2) * (a3 * (1 - u1 - u2 - a3)) = u1 * u2 * a3 * (1 - u1 - u2 - a3) := by ring
    rw [this]
  have h2 : ((1 : Real) / (u1 * u2)) * ((1 : Real) / (b3 * ((1 - u1 - u2) - b3))) =
      (1 : Real) / (u1 * u2 * b3 * (1 - u1 - u2 - b3)) := by
    rw [one_div_mul_one_div]
    have : (u1 * u2) * (b3 * (1 - u1 - u2 - b3)) = u1 * u2 * b3 * (1 - u1 - u2 - b3) := by ring
    rw [this]
  have halg :
      ((1 : Real) / (u1 * u2)) *
        (((b3 - a3) / 2) *
          ((1 : Real) / (a3 * ((1 - u1 - u2) - a3)) +
            (1 : Real) / (b3 * ((1 - u1 - u2) - b3)))) =
      ((b3 - a3) / 2) *
        ((1 : Real) / (u1 * u2 * a3 * (1 - u1 - u2 - a3)) +
          (1 : Real) / (u1 * u2 * b3 * (1 - u1 - u2 - b3))) := by
    calc ((1 : Real) / (u1 * u2)) *
          (((b3 - a3) / 2) *
            ((1 : Real) / (a3 * ((1 - u1 - u2) - a3)) +
              (1 : Real) / (b3 * ((1 - u1 - u2) - b3))))
        = ((b3 - a3) / 2) *
            (((1 : Real) / (u1 * u2)) * ((1 : Real) / (a3 * ((1 - u1 - u2) - a3))) +
             ((1 : Real) / (u1 * u2)) * ((1 : Real) / (b3 * ((1 - u1 - u2) - b3)))) := by ring
      _ = ((b3 - a3) / 2) *
            ((1 : Real) / (u1 * u2 * a3 * (1 - u1 - u2 - a3)) +
              (1 : Real) / (u1 * u2 * b3 * (1 - u1 - u2 - b3))) := by rw [h1, h2]
  linarith

/-- Pointwise 3D simplex denominator and integrand upper bound on every active cell of `Δ_4(η)`:
    whenever `0 < a1 ≤ u1 ≤ b1`, `0 < a2 ≤ u2 ≤ b2`, `0 < a3 ≤ u3 ≤ U3`, and `u1 + u2 + 2 * u3 ≤ 1`,
    letting `V4 := max a3 (1 - (b1 + b2 + U3))`, one has `0 < V4`, `V4 ≤ 1 - u1 - u2 - u3`, and
    `1 / (u1 * u2 * u3 * (1 - u1 - u2 - u3)) ≤ 1 / (a1 * a2 * a3 * V4)`. -/
theorem pointwise_c4_simplex_integrand_le_inv_box
    {a1 b1 a2 b2 a3 U3 u1 u2 u3 : Real}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hu1 : a1 ≤ u1 ∧ u1 ≤ b1) (hu2 : a2 ≤ u2 ∧ u2 ≤ b2) (hu3 : a3 ≤ u3 ∧ u3 ≤ U3)
    (hsimp : u1 + u2 + 2 * u3 ≤ 1) :
    let V4 := max a3 (1 - (b1 + b2 + U3))
    0 < V4 ∧ V4 ≤ 1 - u1 - u2 - u3 ∧
      (1 : Real) / (u1 * u2 * u3 * (1 - u1 - u2 - u3)) ≤
        (1 : Real) / (a1 * a2 * a3 * V4) := by
  intro V4
  have hV4_pos : 0 < V4 := lt_of_lt_of_le ha3 (le_max_left _ _)
  have hV4_le : V4 ≤ 1 - u1 - u2 - u3 := by
    dsimp [V4]
    apply max_le
    · linarith [hu3.1, hsimp]
    · linarith [hu1.2, hu2.2, hu3.2]
  refine ⟨hV4_pos, hV4_le, ?_⟩
  have hbox_pos : 0 < a1 * a2 * a3 * V4 :=
    mul_pos (mul_pos (mul_pos ha1 ha2) ha3) hV4_pos
  have hu1_nn : 0 ≤ u1 := le_trans (le_of_lt ha1) hu1.1
  have hu2_nn : 0 ≤ u2 := le_trans (le_of_lt ha2) hu2.1
  have hu3_nn : 0 ≤ u3 := le_trans (le_of_lt ha3) hu3.1
  have h12 : a1 * a2 ≤ u1 * u2 := mul_le_mul hu1.1 hu2.1 (le_of_lt ha2) hu1_nn
  have h123 : a1 * a2 * a3 ≤ u1 * u2 * u3 :=
    mul_le_mul h12 hu3.1 (le_of_lt ha3) (mul_nonneg hu1_nn hu2_nn)
  have hprod_ge : a1 * a2 * a3 * V4 ≤ u1 * u2 * u3 * (1 - u1 - u2 - u3) :=
    mul_le_mul h123 hV4_le (le_of_lt hV4_pos) (mul_nonneg (mul_nonneg hu1_nn hu2_nn) hu3_nn)
  exact one_div_le_one_div_of_le hbox_pos hprod_ge

/-- Exact 3D Iterated `intervalIntegral` Upper Bound on Diagonal Simplex Tetrahedra
    (`i = j ∧ j = k` branch of `c4CellRatEta320` and `c4CellRatEta532`):
    integrating any function bounded by `1 / (a * a * a * V4)` over `{a ≤ u1 ≤ u2 ≤ u3 ≤ U}` is
    bounded by `(U - a)^3 / (6 * a * a * a * V4)`. -/
theorem intervalIntegral_3d_diagonal_tetrahedron_le
    {a U V4 : Real} (f : Real → Real → Real → Real)
    (haU : a ≤ U)
    (hInt3 : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U,
      IntervalIntegrable (f u1 u2) MeasureTheory.volume u2 U)
    (hInt2 : ∀ u1 ∈ Set.Icc a U,
      IntervalIntegrable (fun u2 => ∫ u3 in u2..U, f u1 u2 u3) MeasureTheory.volume u1 U)
    (hInt1 : IntervalIntegrable
      (fun u1 => ∫ u2 in u1..U, (∫ u3 in u2..U, f u1 u2 u3)) MeasureTheory.volume a U)
    (hbound : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U, ∀ u3 ∈ Set.Icc u2 U,
      f u1 u2 u3 ≤ (1 : Real) / (a * a * a * V4)) :
    (∫ u1 in a..U, (∫ u2 in u1..U, (∫ u3 in u2..U, f u1 u2 u3))) ≤
      (U - a) ^ 3 / (6 * a * a * a * V4) := by
  let C : Real := (1 : Real) / (a * a * a * V4)
  have hStep3 : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U,
      (∫ u3 in u2..U, f u1 u2 u3) ≤ C * (U - u2) := by
    intro u1 hu1 u2 hu2
    have hc : IntervalIntegrable (fun _ : Real => C) MeasureTheory.volume u2 U :=
      continuous_const.intervalIntegrable u2 U
    have hm := intervalIntegral.integral_mono_on hu2.2 (hInt3 u1 hu1 u2 hu2) hc
      (fun u3 hu3 => hbound u1 hu1 u2 hu2 u3 hu3)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hStep2 : ∀ u1 ∈ Set.Icc a U,
      (∫ u2 in u1..U, (∫ u3 in u2..U, f u1 u2 u3)) ≤ (C / 2) * (U - u1) ^ 2 := by
    intro u1 hu1
    have hr2 : IntervalIntegrable (fun u2 : Real => C * (U - u2)) MeasureTheory.volume u1 U :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable u1 U
    have hm := intervalIntegral.integral_mono_on hu1.2 (hInt2 u1 hu1) hr2 (hStep3 u1 hu1)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_right_eq_half_sq] at hm
    linarith
  have hr1 : IntervalIntegrable (fun u1 : Real => (C / 2) * (U - u1) ^ 2)
      MeasureTheory.volume a U :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable a U
  have ho := intervalIntegral.integral_mono_on haU hInt1 hr1 hStep2
  rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_right_sq_eq_third_cube] at ho
  have halg : (C / 2) * ((U - a) ^ 3 / 3) = (U - a) ^ 3 / (6 * a * a * a * V4) := by
    dsimp [C]
    have h6 : 6 * a * a * a * V4 = 6 * (a * a * a * V4) := by ring
    rw [h6, ← div_div]
    ring
  linarith

/-! ### Part 3: General `δ_{00}` Fourth-Trace & Pythagorean Cherry-Dispersion Bridge (`Paper 6` Thm 1.2(1)) -/

/-- Exact Orthonormal Pythagorean Cherry-Dispersion Identity (`Paper 6` Theorem 1.2(1)):
    For any real matrix `A : Matrix ι₁ ι₂ Real` and unit vector `u₀ : ι₁ → Real` (`∑ u₀_i² = 1`),
    setting `s := u₀ᵀ A v₀`, the orthogonal row-degree residual `y := A v₀ - s u₀` satisfies
    `u₀ᵀ y = 0` and `‖y‖₂² = ‖A v₀‖₂² - s²`. -/
theorem pythagorean_cherry_residual_norm_sq
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₂ Real) (u₀ : ι₁ → Real) (v₀ : ι₂ → Real)
    (hu : (∑ i : ι₁, (u₀ i) ^ 2) = 1) :
    let s : Real := ∑ i : ι₁, ∑ j : ι₂, u₀ i * A i j * v₀ j
    let y : ι₁ → Real := fun i => (∑ j : ι₂, A i j * v₀ j) - s * u₀ i
    (∑ i : ι₁, u₀ i * y i) = 0 ∧
      (∑ i : ι₁, (y i) ^ 2) = (∑ i : ι₁, (∑ j : ι₂, A i j * v₀ j) ^ 2) - s ^ 2 := by
  intro s y
  have hs_dot : (∑ i : ι₁, u₀ i * (∑ j : ι₂, A i j * v₀ j)) = s := by
    dsimp [s]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have horth : (∑ i : ι₁, u₀ i * y i) = 0 := by
    have hexp : ∀ i : ι₁,
        u₀ i * y i = u₀ i * (∑ j : ι₂, A i j * v₀ j) - s * (u₀ i) ^ 2 := by
      intro i; dsimp [y]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_dot, hu]
    ring
  refine ⟨horth, ?_⟩
  have hsq : ∀ i : ι₁,
      (y i) ^ 2 =
        (∑ j : ι₂, A i j * v₀ j) ^ 2 -
          2 * s * (u₀ i * (∑ j : ι₂, A i j * v₀ j)) +
          s ^ 2 * (u₀ i) ^ 2 := by
    intro i; dsimp [y]; ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs_dot, hu]
  ring

/-- General `δ_{00}` Rank-1 Shifted Fourth-Trace Identity (`Paper 6` Theorem 1.2(1)):
    When `A = C + (s0 + d00) u₀ v₀ᵀ` and `A0 = C + d00 u₀ v₀ᵀ` (`u₀ᵀ C v₀ = 0`),
      `Tr((Aᵀ A)^2) - Tr((A0ᵀ A0)^2)
        = ((s0 + d00)^4 - d00^4) + 2 ((s0 + d00)^2 - d00^2) (‖Cᵀ u₀‖₂² + ‖C v₀‖₂²)
          + 4 s0 (u₀ᵀ C Cᵀ C v₀)`. -/
theorem rank1_shifted_fourth_trace_general_d00_identity
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C : Matrix ι₁ ι₂ Real) (u₀ : ι₁ → Real) (v₀ : ι₂ → Real) (s0 d00 : Real)
    (hu : (∑ i : ι₁, (u₀ i) ^ 2) = 1)
    (hv : (∑ j : ι₂, (v₀ j) ^ 2) = 1)
    (horth : (∑ i : ι₁, ∑ j : ι₂, u₀ i * C i j * v₀ j) = 0) :
    let A : Matrix ι₁ ι₂ Real := fun i j => C i j + (s0 + d00) * u₀ i * v₀ j
    let A0 : Matrix ι₁ ι₂ Real := fun i j => C i j + d00 * u₀ i * v₀ j
    Matrix.trace ((A.transpose * A) * (A.transpose * A)) -
      Matrix.trace ((A0.transpose * A0) * (A0.transpose * A0)) =
    ((s0 + d00) ^ 4 - d00 ^ 4) +
      2 * ((s0 + d00) ^ 2 - d00 ^ 2) *
        ((∑ j : ι₂, (∑ i : ι₁, u₀ i * C i j) ^ 2) +
          (∑ i : ι₁, (∑ j : ι₂, C i j * v₀ j) ^ 2)) +
      4 * s0 *
        (∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
          u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂) := by
  intro A A0
  have h1 := rank1_shifted_fourth_trace_exact_identity C u₀ v₀ (s0 + d00) hu hv horth
  have h2 := rank1_shifted_fourth_trace_exact_identity C u₀ v₀ d00 hu hv horth
  dsimp only [] at h1 h2
  linarith

/-- Quantitative Fourth-Trace Lower-Bound Bridge (`Paper 6` Theorem 1.2(1)):
    Whenever `0 ≤ eps0`, `2 * eps0 ≤ s0`, `|d00| ≤ eps0`, and the cubic cross term satisfies
    `|u₀ᵀ C Cᵀ C v₀| ≤ errCross`, one has
      `Tr((Aᵀ A)^2) - Tr((A0ᵀ A0)^2) ≥ (s0 - eps0)^4 - eps0^4 - 4 * s0 * errCross`. -/
theorem fourth_trace_lower_bound_of_cherry_dispersion
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C : Matrix ι₁ ι₂ Real) (u₀ : ι₁ → Real) (v₀ : ι₂ → Real)
    {s0 d00 eps0 errCross : Real}
    (hu : (∑ i : ι₁, (u₀ i) ^ 2) = 1)
    (hv : (∑ j : ι₂, (v₀ j) ^ 2) = 1)
    (horth : (∑ i : ι₁, ∑ j : ι₂, u₀ i * C i j * v₀ j) = 0)
    (heps0_nn : 0 ≤ eps0) (heps0_half : 2 * eps0 ≤ s0)
    (hd00 : |d00| ≤ eps0)
    (hcross :
      |∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
        u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂| ≤ errCross) :
    let A : Matrix ι₁ ι₂ Real := fun i j => C i j + (s0 + d00) * u₀ i * v₀ j
    let A0 : Matrix ι₁ ι₂ Real := fun i j => C i j + d00 * u₀ i * v₀ j
    (s0 - eps0) ^ 4 - eps0 ^ 4 - 4 * s0 * errCross ≤
      Matrix.trace ((A.transpose * A) * (A.transpose * A)) -
        Matrix.trace ((A0.transpose * A0) * (A0.transpose * A0)) := by
  intro A A0
  have hid := rank1_shifted_fourth_trace_general_d00_identity C u₀ v₀ s0 d00 hu hv horth
  dsimp only [] at hid
  have hd_bounds := abs_le.mp hd00
  have hcr_bounds := abs_le.mp hcross
  have hs0_nn : 0 ≤ s0 := by linarith
  have hs_ge : s0 - eps0 ≤ s0 + d00 := by linarith
  have hs_sub_nn : 0 ≤ s0 - eps0 := by linarith
  have heps_le_sub : eps0 ≤ s0 - eps0 := by linarith
  have hd_sq_le : d00 ^ 2 ≤ eps0 ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg heps0_nn])
  have hd_pow4_le : d00 ^ 4 ≤ eps0 ^ 4 := by
    have : d00 ^ 4 = d00 ^ 2 * d00 ^ 2 := by ring
    have h2 : eps0 ^ 4 = eps0 ^ 2 * eps0 ^ 2 := by ring
    rw [this, h2]
    exact mul_self_le_mul_self (sq_nonneg d00) hd_sq_le
  have hs_sq_ge : (s0 - eps0) ^ 2 ≤ (s0 + d00) ^ 2 := by
    simpa only [← sq] using mul_self_le_mul_self hs_sub_nn hs_ge
  have hs_pow4_ge : (s0 - eps0) ^ 4 ≤ (s0 + d00) ^ 4 := by
    have h1 : (s0 - eps0) ^ 4 = (s0 - eps0) ^ 2 * (s0 - eps0) ^ 2 := by ring
    have h2 : (s0 + d00) ^ 4 = (s0 + d00) ^ 2 * (s0 + d00) ^ 2 := by ring
    rw [h1, h2]
    exact mul_self_le_mul_self (sq_nonneg _) hs_sq_ge
  have hex_sq_ge : eps0 ^ 2 ≤ (s0 - eps0) ^ 2 := by
    simpa only [← sq] using mul_self_le_mul_self heps0_nn heps_le_sub
  have hdiff_sq_nn : 0 ≤ (s0 + d00) ^ 2 - d00 ^ 2 := by linarith
  have hxy_nn :
      0 ≤ (∑ j : ι₂, (∑ i : ι₁, u₀ i * C i j) ^ 2) +
            (∑ i : ι₁, (∑ j : ι₂, C i j * v₀ j) ^ 2) :=
    add_nonneg
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hquad_nn :
      0 ≤ 2 * ((s0 + d00) ^ 2 - d00 ^ 2) *
            ((∑ j : ι₂, (∑ i : ι₁, u₀ i * C i j) ^ 2) +
              (∑ i : ι₁, (∑ j : ι₂, C i j * v₀ j) ^ 2)) := by
    positivity
  have hcross_lb :
      -(4 * s0 * errCross) ≤
        4 * s0 *
          (∑ i₁ : ι₁, ∑ j₁ : ι₂, ∑ i₂ : ι₁, ∑ j₂ : ι₂,
            u₀ i₁ * C i₁ j₁ * C i₂ j₁ * C i₂ j₂ * v₀ j₂) := by
    have hmul := mul_le_mul_of_nonneg_left hcr_bounds.1 (by positivity : 0 ≤ 4 * s0)
    linarith
  linarith

/-! ### Part 4: Two-Super-`Y` Negative `U`-Rough Triprime Stratum (`Paper 7` Theorem 1.4(vii)) -/

/-- Two-Super-`Y` Negative `U`-Rough Triprime Theorem (`Paper 7` Theorem 1.4(vii)):
    Whenever `1 ≤ U < q1 ≤ V ≤ Y < q2 < q3` (`q1, q2, q3` prime), `muIIUV U V (q1 * q2 * q3) = -1`
    while the `5` proper divisors `{q2, q3, q1*q2, q1*q3, q2*q3}` exceeding `Y` evaluate
    `K_UV U V Y (q1 * q2 * q3) = -log q1 < 0` (active even for `δ ∈ (0, 1/6)` when `α_U < 2 δ`). -/
theorem K_UV_two_super_Y_triprime_neg {U V Y q1 q2 q3 : Nat}
    (_hU : 1 ≤ U) (hVY : V ≤ Y)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hUq1 : U < q1) (hq1V : q1 ≤ V) (hYq2 : Y < q2) (h23 : q2 < q3) :
    K_UV U V Y (q1 * q2 * q3) = -Real.log (q1 : Real) ∧
    K_UV U V Y (q1 * q2 * q3) < 0 := by
  have h12 : q1 < q2 := lt_of_le_of_lt (le_trans hq1V hVY) hYq2
  have h13 : q1 < q3 := lt_trans h12 h23
  have hVq2 : V < q2 := lt_of_le_of_lt hVY hYq2
  have hVq3 : V < q3 := lt_trans hVq2 h23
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
  have hmuII : muIIUV U V (q1 * q2 * q3) = -1 := by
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
    have hf_q1 : q1.divisors.filter (fun v => V < v) = ∅ := by
      rw [hq1.divisors]; ext v; simp; omega
    have hf_gt : ∀ {p : Nat}, Nat.Prime p → V < p →
        p.divisors.filter (fun v => V < v) = {p} := by
      intro p hp hVp
      rw [hp.divisors]
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hv⟩
        · omega
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hVp⟩
    have hf_mixed : ∀ {b : Nat}, Nat.Prime b → V < b →
        (q1 * b).divisors.filter (fun v => V < v) = {b, q1 * b} := by
      intro b hb hVb
      have hqb : q1 < b := lt_of_le_of_lt hq1V hVb
      have hqb_gt : b < q1 * b := by nlinarith
      rw [divisors_of_prime_mul_prime hq1 hb hqb]
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
        · omega
        · omega
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hVb⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩
    have hf_23 : (q2 * q3).divisors.filter (fun v => V < v) = {q2, q3, q2 * q3} := by
      rw [divisors_of_prime_mul_prime hq2 hq3 h23]
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
        · omega
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hVq2⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hVq3⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩
    rw [hfiltU, Finset.sum_insert hnm_q1, Finset.sum_insert hnm_q2, Finset.sum_insert hnm_q3,
        Finset.sum_insert hnm_12, Finset.sum_insert hnm_13, Finset.sum_insert hnm_23,
        Finset.sum_singleton,
        hdiv_q1, hdiv_q2, hdiv_q3, hdiv_12, hdiv_13, hdiv_23, hdiv_123,
        hf_23, hf_mixed hq3 hVq3, hf_mixed hq2 hVq2,
        hf_gt hq3 hVq3, hf_gt hq2 hVq2, hf_q1, hf_1]
    have h23_n1 : q2 ∉ ({q3, q2 * q3} : Finset Nat) := by simp; omega
    have h23_n2 : q3 ∉ ({q2 * q3} : Finset Nat) := by simp; omega
    have hm13_n : q3 ∉ ({q1 * q3} : Finset Nat) := by simp; omega
    have hm12_n : q2 ∉ ({q1 * q2} : Finset Nat) := by simp; omega
    rw [Finset.sum_insert h23_n1, Finset.sum_insert h23_n2,
        Finset.sum_insert hm13_n, Finset.sum_insert hm12_n]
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
      -Real.log ((q1 * q2 * q3 : Nat) : Real) - Real.log (q1 : Real) := by
    have hmnz : q1 * q2 * q3 ≠ 0 := by omega
    have hYq3 : Y < q3 := lt_trans hYq2 h23
    have hprop_eq :
        (q1 * q2 * q3).properDivisors.filter (fun d => Y < d) =
          {q2, q3, q1 * q2, q1 * q3, q2 * q3} := by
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
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact False.elim ((lt_irrefl _) hlt)
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) q3, by omega⟩, hYq2⟩
        · exact ⟨⟨dvd_mul_left _ (q1 * q2), by omega⟩, hYq3⟩
        · exact ⟨⟨dvd_mul_right _ _, by omega⟩, by omega⟩
        · exact ⟨⟨⟨q2, by ring⟩, by omega⟩, by omega⟩
        · exact ⟨⟨⟨q1, by ring⟩, by omega⟩, by omega⟩
    unfold superYProperSum
    rw [hprop_eq]
    have hp1 : q2 ∉ ({q3, q1 * q2, q1 * q3, q2 * q3} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hp2 : q3 ∉ ({q1 * q2, q1 * q3, q2 * q3} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12_ne_q3.symm, by omega, by omega⟩
    have hp3 : q1 * q2 ∉ ({q1 * q3, q2 * q3} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by omega, by omega⟩
    have hp4 : q1 * q3 ∉ ({q2 * q3} : Finset Nat) := by
      simp only [Finset.mem_singleton]; omega
    have hm1 : moebius q1 = -1 := ArithmeticFunction.moebius_apply_prime hq1
    have hm2 : moebius q2 = -1 := ArithmeticFunction.moebius_apply_prime hq2
    have hm3 : moebius q3 = -1 := ArithmeticFunction.moebius_apply_prime hq3
    have hm12 : moebius (q1 * q2) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq2 h12, hm1]; ring
    have hm13 : moebius (q1 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq3 h13, hm1]; ring
    have hm23 : moebius (q2 * q3) = 1 := by
      rw [moebius_mul_prime_of_dvd_lt hq2.pos (dvd_refl q2) hq3 h23, hm2]; ring
    rw [Finset.sum_insert hp1, Finset.sum_insert hp2, Finset.sum_insert hp3,
        Finset.sum_insert hp4, Finset.sum_singleton,
        hm2, hm3, hm12, hm13, hm23]
    have hq10 : (q1 : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq1.ne_zero
    have hq20 : (q2 : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq2.ne_zero
    have hq30 : (q3 : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq3.ne_zero
    have h120 : ((q1 : Real) * (q2 : Real)) ≠ 0 := mul_ne_zero hq10 hq20
    push_cast
    rw [Real.log_mul hq10 hq20, Real.log_mul hq10 hq30, Real.log_mul hq20 hq30,
        Real.log_mul h120 hq30, Real.log_mul hq10 hq20]
    ring
  have hK : K_UV U V Y (q1 * q2 * q3) = -Real.log (q1 : Real) := by
    unfold K_UV
    rw [hmuII, hsup]
    norm_num
    ring
  refine ⟨hK, ?_⟩
  rw [hK]
  have hlog_pos : (0 : Real) < Real.log (q1 : Real) :=
    Real.log_pos (by exact_mod_cast hq1_gt1)
  linarith

/-- Concrete `δ < 1/6`-compatible negative `U`-rough triprime witness:
    `K_UV 2 12 18 (3 * 19 * 23) = K_UV 2 12 18 1311 = -log 3 < 0`. -/
theorem K_UV_two_super_Y_witness_1311 :
    K_UV 2 12 18 1311 = -Real.log 3 ∧ K_UV 2 12 18 1311 < 0 := by
  have h1311 : (1311 : Nat) = 3 * 19 * 23 := by norm_num
  rw [h1311]
  have hw := K_UV_two_super_Y_triprime_neg (U := 2) (V := 12) (Y := 18)
    (q1 := 3) (q2 := 19) (q3 := 23) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  norm_num at hw
  exact hw

/-! ### Part 5: Global-Optimum `η = 5 / 32` (`10874 / 10000`) Certificate & De-Opaqued Binary Goldbach -/

lemma pow5_lt_pow5_of_lt {a b : Nat} (h : a < b) : a ^ 5 < b ^ 5 := by
  have h1 : a + 1 ≤ b := h
  have h2 : (a + 1) ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left h1 5
  have h3 : (a + 1) ^ 5 = a ^ 5 + 5 * a ^ 4 + 10 * a ^ 3 + 10 * a ^ 2 + 5 * a + 1 := by ring
  omega

lemma exists_pow5_le_pow32 (m : Nat) : ∃ z : Nat, m ^ 5 ≤ z ^ 32 := by
  refine ⟨m + 1, ?_⟩
  have h1 : m ^ 5 ≤ (m + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ m) 5
  have h2 : (m + 1) ^ 5 ≤ (m + 1) ^ 32 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by decide : 5 ≤ 32)
  exact le_trans h1 h2

/-- Computable integer ceiling `⌈m^{5/32}⌉`, defined as the least `z : Nat` with `m ^ 5 ≤ z ^ 32`. -/
def ceilFiveThirtySecondsPow (m : Nat) : Nat :=
  Nat.find (exists_pow5_le_pow32 m)

theorem pow5_le_ceilFiveThirtySecondsPow_pow32 (m : Nat) :
    m ^ 5 ≤ (ceilFiveThirtySecondsPow m) ^ 32 :=
  Nat.find_spec (exists_pow5_le_pow32 m)

theorem two_le_ceilFiveThirtySecondsPow {m : Nat} (hm : 2 ≤ m) :
    2 ≤ ceilFiveThirtySecondsPow m := by
  have hspec := pow5_le_ceilFiveThirtySecondsPow_pow32 m
  have hm5 : 32 ≤ m ^ 5 := by
    have : (2 : Nat) ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left hm 5
    norm_num at this
    exact this
  by_contra hlt
  have h01 : ceilFiveThirtySecondsPow m = 0 ∨ ceilFiveThirtySecondsPow m = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0] at hspec; norm_num at hspec; omega
  · rw [h1] at hspec; norm_num at hspec; omega

/-- Empty `Ω ≥ 7` tail theorem at `η = 5 / 32`:
    Whenever `1 < n < twoN`, `1 ≤ z ≤ n.minFac`, and `twoN ^ 5 ≤ z ^ 32`, necessarily `Ω(n) ≤ 6`. -/
theorem cardFactors_le_six_of_pow5_le_pow32 {z n twoN : Nat}
    (_hn1 : 1 < n) (hnt : n < twoN) (hz1 : 1 ≤ z) (hz : z ≤ n.minFac) (h32 : twoN ^ 5 ≤ z ^ 32) :
    ArithmeticFunction.cardFactors n ≤ 6 := by
  have hn0 : n ≠ 0 := by omega
  have hpow : z ^ ArithmeticFunction.cardFactors n ≤ n := pow_cardFactors_le_of_le_minFac hn0 hz
  by_contra hgt
  have hge7 : 7 ≤ ArithmeticFunction.cardFactors n := by omega
  have hz7_le : z ^ 7 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by omega : 0 < z) hge7) hpow
  have hz7_lt : z ^ 7 < twoN := lt_of_le_of_lt hz7_le hnt
  have hz35_lt : z ^ 35 < twoN ^ 5 := by
    have hp5 := pow5_lt_pow5_of_lt hz7_lt
    have heq : (z ^ 7) ^ 5 = z ^ 35 := by ring
    omega
  have hz32_le : z ^ 32 ≤ z ^ 35 :=
    Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 32 ≤ 35)
  omega

/-- Exact 3-way disjoint `Finset` cardinality partition at `η = 5 / 32` (`twoN ^ 5 ≤ z ^ 32`):
    `#siftedRoughSet = #roughPrimeGoldbachSet + #omega23RoughSet + #omega456RoughSet`. -/
theorem siftedRoughSet_card_partition_eta532 {twoN z : Nat}
    (hz1 : 1 ≤ z) (h32 : twoN ^ 5 ≤ z ^ 32) :
    (siftedRoughSet twoN z).card =
      (roughPrimeGoldbachSet twoN z).card +
        (omega23RoughSet twoN z).card +
        (omega456RoughSet twoN z).card := by
  have hdisj12 : Disjoint (roughPrimeGoldbachSet twoN z) (omega23RoughSet twoN z) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [roughPrimeGoldbachSet, omega23RoughSet, Finset.mem_filter] at hn1 hn2
    omega
  have hdisj123 :
      Disjoint (roughPrimeGoldbachSet twoN z ∪ omega23RoughSet twoN z) (omega456RoughSet twoN z) := by
    rw [Finset.disjoint_left]
    intro n hn12 hn456
    rw [Finset.mem_union] at hn12
    simp only [roughPrimeGoldbachSet, omega23RoughSet, omega456RoughSet, Finset.mem_filter]
      at hn12 hn456
    rcases hn12 with hn1 | hn2 <;> omega
  have hunion :
      (roughPrimeGoldbachSet twoN z ∪ omega23RoughSet twoN z) ∪ omega456RoughSet twoN z =
        siftedRoughSet twoN z := by
    ext n
    simp only [Finset.mem_union, roughPrimeGoldbachSet, omega23RoughSet, omega456RoughSet,
      Finset.mem_filter]
    constructor
    · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
    · intro hs
      have hIoo : n ∈ Finset.Ioo 1 twoN := (Finset.mem_filter.mp hs).1
      have hzmin : z ≤ n.minFac := (Finset.mem_filter.mp hs).2.1
      have hn1 : 1 < n := (Finset.mem_Ioo.mp hIoo).1
      have hnt : n < twoN := (Finset.mem_Ioo.mp hIoo).2
      have hge1 : 1 ≤ ArithmeticFunction.cardFactors n := one_le_cardFactors_of_one_lt hn1
      have hle6 : ArithmeticFunction.cardFactors n ≤ 6 :=
        cardFactors_le_six_of_pow5_le_pow32 hn1 hnt hz1 hzmin h32
      have hcases :
          ArithmeticFunction.cardFactors n = 1 ∨
            (ArithmeticFunction.cardFactors n = 2 ∨ ArithmeticFunction.cardFactors n = 3) ∨
            (ArithmeticFunction.cardFactors n = 4 ∨
             ArithmeticFunction.cardFactors n = 5 ∨
             ArithmeticFunction.cardFactors n = 6) := by
        omega
      rcases hcases with h1 | h23 | h456
      · exact Or.inl (Or.inl ⟨hs, h1⟩)
      · exact Or.inl (Or.inr ⟨hs, h23⟩)
      · exact Or.inr ⟨hs, h456⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12]

/-- Real-valued sifted lower bound on `#fullGoldbachPrimeSet` at `z = ceilFiveThirtySecondsPow twoN`. -/
theorem fullGoldbachPrimeSet_real_lb_at_eta532 {twoN : Nat} (h2 : 2 ≤ twoN) :
    ((fullGoldbachPrimeSet twoN).card : Real) ≥
      ((siftedRoughSet twoN (ceilFiveThirtySecondsPow twoN)).card : Real) -
        ((omega23RoughSet twoN (ceilFiveThirtySecondsPow twoN)).card : Real) -
        ((omega456RoughSet twoN (ceilFiveThirtySecondsPow twoN)).card : Real) := by
  let z := ceilFiveThirtySecondsPow twoN
  have hz2 : 2 ≤ z := two_le_ceilFiveThirtySecondsPow h2
  have h32 : twoN ^ 5 ≤ z ^ 32 := pow5_le_ceilFiveThirtySecondsPow_pow32 twoN
  have hpart := siftedRoughSet_card_partition_eta532 (by omega : 1 ≤ z) h32
  have hle := roughPrimeGoldbachSet_card_le_full twoN z
  have hpartR : ((siftedRoughSet twoN z).card : Real) =
      ((roughPrimeGoldbachSet twoN z).card : Real) + ((omega23RoughSet twoN z).card : Real) +
        ((omega456RoughSet twoN z).card : Real) := by
    exact_mod_cast hpart
  have hleR : ((roughPrimeGoldbachSet twoN z).card : Real) ≤
      ((fullGoldbachPrimeSet twoN).card : Real) := by
    exact_mod_cast hle
  linarith

/-- Strict rational lower bound on `log(11/5) = 2 * atanh(3/8)` via 12-term series. -/
def log11_5RatLo : Rat :=
  (List.range 12).foldl
    (fun acc k =>
      acc + ((2 * (3 ^ (2 * k + 1)) : Nat) : Rat) /
        ((((2 * k + 1) * (8 ^ (2 * k + 1)) : Nat) : Rat)))
    0

/-- Strict rational upper bound on `c_2(5/32) = log(27/5) = 2 * log 2 + 2 * atanh(7/47)`. -/
def c2Eta532RatUpper : Rat :=
  let log27_20 := (List.range 5).foldl
    (fun acc k =>
      acc + ((2 * (7 ^ (2 * k + 1)) : Nat) : Rat) /
        ((((2 * k + 1) * (47 ^ (2 * k + 1)) : Nat) : Rat)))
    0
  2 * log2RatHi + log27_20 +
    ((2209 * (7 ^ 11) : Nat) : Rat) / ((11880 * (47 ^ 11) : Nat) : Rat)

/-- Exact 1-line 5-simplex Jacobian upper bound on `c_6(5/32) <= 1 / 1406250`. -/
def c6Eta532RatUpper : Rat := 1 / 1406250

/-- Per-cell exact rational upper bound for `c_3(5/32)` (`D3 = 192 * M3`, `I = 30 * M3 + 34 * i`). -/
def c3CellRatEta532 (M3 i j : Nat) : Rat :=
  let D3 := 192 * M3
  let I := 30 * M3 + 34 * i
  let B1 := I + 34
  let J := 30 * M3 + 34 * j
  let B2 := J + 34
  if j < i then 0
  else if I + 2 * J ≥ D3 then 0
  else if i < j ∧ B1 + 2 * B2 ≤ D3 then
    let numBase := ((289 * D3 : Nat) : Rat)
    numBase / ((I * J * (D3 - I - J) : Nat) : Rat) +
    numBase / ((B1 * J * (D3 - B1 - J) : Nat) : Rat) +
    numBase / ((I * B2 * (D3 - I - B2) : Nat) : Rat) +
    numBase / ((B1 * B2 * (D3 - B1 - B2) : Nat) : Rat)
  else
    let U := min B2 (81 * M3 - 17 * i)
    if U ≤ J then 0
    else
      let V := max J (D3 - (B1 + U))
      if i = j then
        ((D3 * (U - J) * (U - J) : Nat) : Rat) / ((2 * I * J * V : Nat) : Rat)
      else if B1 + 2 * J ≤ D3 then
        let twoAvgU := min (2 * B2) (162 * M3 - 34 * i - 17)
        ((17 * D3 * (twoAvgU - 2 * J) : Nat) : Rat) / ((I * J * V : Nat) : Rat)
      else
        ((34 * D3 * (U - J) : Nat) : Rat) / ((I * J * V : Nat) : Rat)

def c3Eta532RatUpper (M3 : Nat := 80) : Rat :=
  (List.range M3).foldl (fun acc1 i =>
    (List.range (2 * M3)).foldl (fun acc2 j => acc2 + c3CellRatEta532 M3 i j) acc1) 0

/-- Per-cell exact rational upper bound for `c_4(5/32)` (`D4 = 64 * M4`, `A = 10 * M4 + 6 * idx`). -/
def c4CellRatEta532 (M4 i j k : Nat) : Rat :=
  let D4 := 64 * M4
  let A1 := 10 * M4 + 6 * i
  let B1 := A1 + 6
  let A2 := 10 * M4 + 6 * j
  let B2 := A2 + 6
  let A3 := 10 * M4 + 6 * k
  let B3 := A3 + 6
  if k < j then 0
  else if A1 + A2 + 2 * A3 ≥ D4 then 0
  else if i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ D4 then
    let numBase := ((27 * D4 : Nat) : Rat)
    (List.range 8).foldl (fun acc m =>
      let u1 := if m % 2 = 0 then A1 else B1
      let u2 := if (m / 2) % 2 = 0 then A2 else B2
      let u3 := if (m / 4) % 2 = 0 then A3 else B3
      let u4 := D4 - u1 - u2 - u3
      acc + numBase / ((u1 * u2 * u3 * u4 : Nat) : Rat)) 0
  else
    let U3 := min B3 (22 * M4 - 3 * (i + j))
    if U3 ≤ A3 then 0
    else
      let V4 := max A3 (D4 - (B1 + B2 + U3))
      let den := A1 * A2 * A3 * V4
      let Del := D4 - A1 - A2 - 2 * A3
      if i = j ∧ j = k then
        let d := U3 - A3
        ((D4 * d * d * d : Nat) : Rat) / ((6 * den : Nat) : Rat)
      else if j = k then
        let d := U3 - A3
        ((3 * D4 * d * d : Nat) : Rat) / ((den : Nat) : Rat)
      else if i = j then
        let vol12Box := if B1 + B2 + 2 * A3 ≤ D4
          then 216 * (min B3 (22 * M4 - 3 * (i + j) - 3) - A3)
          else 216 * (U3 - A3)
        let vol12 := min vol12Box ((Del * Del * Del) / 2)
        ((D4 * vol12 : Nat) : Rat) / ((12 * den : Nat) : Rat)
      else
        let vol12Box := if B1 + B2 + 2 * A3 ≤ D4
          then 432 * (min B3 (22 * M4 - 3 * (i + j) - 3) - A3)
          else 432 * (U3 - A3)
        let vol12 := min vol12Box (Del * Del * Del)
        ((D4 * vol12 : Nat) : Rat) / ((12 * den : Nat) : Rat)

def c4Eta532RatUpper (M4 : Nat := 28) : Rat :=
  (List.range M4).foldl (fun acc1 i =>
    let D4 := 64 * M4
    let A1 := 10 * M4 + 6 * i
    (List.range (2 * M4)).foldl (fun acc2 j =>
      if j < i then acc2
      else if A1 + 3 * (10 * M4 + 6 * j) ≥ D4 then acc2
      else (List.range (2 * M4)).foldl (fun acc3 k => acc3 + c4CellRatEta532 M4 i j k) acc2
    ) acc1) 0

/-- Per-cell exact rational upper bound for `c_5(5/32)` (`D5 = 320 * M5`, `A = 50 * M5 + 14 * idx`). -/
def c5CellRatEta532 (M5 i1 i2 i3 i4 : Nat) : Rat :=
  let D5 := 320 * M5
  let A1 := 50 * M5 + 14 * i1
  let B1 := A1 + 14
  let A2 := 50 * M5 + 14 * i2
  let B2 := A2 + 14
  let A3 := 50 * M5 + 14 * i3
  let B3 := A3 + 14
  let A4 := 50 * M5 + 14 * i4
  let B4 := A4 + 14
  if i4 < i3 then 0
  else if A1 + A2 + A3 + 2 * A4 ≥ D5 then 0
  else
    let U4 := min B4 (85 * M5 - 7 * (i1 + i2 + i3))
    if U4 ≤ A4 then 0
    else if i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ D5 then
      (List.range 16).foldl (fun acc m =>
        let u1 := if m % 2 = 0 then A1 else B1
        let u2 := if (m / 2) % 2 = 0 then A2 else B2
        let u3 := if (m / 4) % 2 = 0 then A3 else B3
        let u4 := if (m / 8) % 2 = 0 then A4 else B4
        let u5 := D5 - u1 - u2 - u3 - u4
        acc + ((2401 * D5 : Nat) : Rat) / ((u1 * u2 * u3 * u4 * u5 : Nat) : Rat)) 0
    else
      let mu24 : Nat :=
        if i1 = i2 ∧ i2 = i3 ∧ i3 = i4 then 1
        else if (i1 = i2 ∧ i2 = i3) ∨ (i2 = i3 ∧ i3 = i4) then 4
        else if i1 = i2 ∧ i3 = i4 then 6
        else if i1 = i2 ∨ i2 = i3 ∨ i3 = i4 then 12
        else 24
      let V5 := max A4 (D5 - (B1 + B2 + B3 + U4))
      ((343 * D5 * (U4 - A4) * mu24 : Nat) : Rat) / ((3 * A1 * A2 * A3 * A4 * V5 : Nat) : Rat)

def c5Eta532RatUpper (M5 : Nat := 10) : Rat :=
  let D5 := 320 * M5
  (List.range M5).foldl (fun acc1 i1 =>
    let A1 := 50 * M5 + 14 * i1
    (List.range (2 * M5)).foldl (fun acc2 i2 =>
      if i2 < i1 then acc2
      else if A1 + 4 * (50 * M5 + 14 * i2) ≥ D5 then acc2
      else (List.range (2 * M5)).foldl (fun acc3 i3 =>
        if i3 < i2 then acc3
        else if A1 + (50 * M5 + 14 * i2) + 3 * (50 * M5 + 14 * i3) ≥ D5 then acc3
        else (List.range (3 * M5)).foldl (fun acc4 i4 => acc4 + c5CellRatEta532 M5 i1 i2 i3 i4) acc3
      ) acc2
    ) acc1) 0

/-- Certified zero-ODE rational lower bound on `K_{2, 3}^{crit}(5/32)`. -/
def k23Eta532RatCert (M5 M4 M3 : Nat) : Rat :=
  (4 * log11_5RatLo - 4 * (c4Eta532RatUpper M4 + c5Eta532RatUpper M5 + c6Eta532RatUpper)) /
    (c2Eta532RatUpper + c3Eta532RatUpper M3)

lemma c2Eta532RatUpper_pos : (0 : Rat) < c2Eta532RatUpper := by
  unfold c2Eta532RatUpper log2RatHi
  have hlo : (0 : Rat) < log2RatLo := log2RatLo_pos
  have hsum : (0 : Rat) ≤ (List.range 5).foldl
      (fun acc k =>
        acc + ((2 * (7 ^ (2 * k + 1)) : Nat) : Rat) /
          ((((2 * k + 1) * (47 ^ (2 * k + 1)) : Nat) : Rat))) 0 := by
    have hstep : ∀ (L : List Nat) (acc : Rat), 0 ≤ acc →
        0 ≤ L.foldl (fun a k =>
          a + ((2 * (7 ^ (2 * k + 1)) : Nat) : Rat) /
            ((((2 * k + 1) * (47 ^ (2 * k + 1)) : Nat) : Rat))) acc := by
      intro L; induction L with
      | nil => intro acc h; exact h
      | cons k tl ih =>
        intro acc h; apply ih
        have ht : (0 : Rat) ≤ ((2 * (7 ^ (2 * k + 1)) : Nat) : Rat) /
            ((((2 * k + 1) * (47 ^ (2 * k + 1)) : Nat) : Rat)) := by positivity
        linarith
    exact hstep (List.range 5) 0 (le_refl 0)
  have hr1 : (0 : Rat) ≤ (18 : Rat) / ((168 * (3 ^ 21) : Nat) : Rat) := by positivity
  have hr2 : (0 : Rat) ≤ ((2209 * (7 ^ 11) : Nat) : Rat) / ((11880 * (47 ^ 11) : Nat) : Rat) := by
    positivity
  linarith

lemma c3CellRatEta532_nonneg (M3 i j : Nat) : (0 : Rat) ≤ c3CellRatEta532 M3 i j := by
  unfold c3CellRatEta532
  dsimp only []
  split_ifs <;> positivity

lemma c3Eta532RatUpper_nonneg (M3 : Nat) : (0 : Rat) ≤ c3Eta532RatUpper M3 := by
  unfold c3Eta532RatUpper
  have hinner : ∀ (L : List Nat) (i : Nat) (acc : Rat), 0 ≤ acc →
      0 ≤ L.foldl (fun a j => a + c3CellRatEta532 M3 i j) acc := by
    intro L i; induction L with
    | nil => intro acc h; exact h
    | cons j tl ih =>
      intro acc h; apply ih
      dsimp only []
      exact add_nonneg h (c3CellRatEta532_nonneg M3 i j)
  have houter : ∀ (L : List Nat) (acc : Rat), 0 ≤ acc →
      0 ≤ L.foldl (fun a i => (List.range (2 * M3)).foldl (fun b j => b + c3CellRatEta532 M3 i j) a) acc := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons i tl ih =>
      intro acc h; exact ih _ (hinner (List.range (2 * M3)) i acc h)
  exact houter (List.range M3) 0 (le_refl 0)

theorem c23Eta532RatUpper_real_pos (M3 : Nat) :
    (0 : Real) < ((c2Eta532RatUpper + c3Eta532RatUpper M3 : Rat) : Real) := by
  have hpos : (0 : Rat) < c2Eta532RatUpper + c3Eta532RatUpper M3 :=
    add_pos_of_pos_of_nonneg c2Eta532RatUpper_pos (c3Eta532RatUpper_nonneg M3)
  exact_mod_cast hpos

/-! #### Pure-`Bool` (`Nat.ble` / `Nat.beq`) Unrolled-Vertex Envelopes at `(10, 28, 80)` (`η = 5/32`) -/

def log11_5NatLo : Nat :=
  (List.range 12).foldl
    (fun acc k => acc + (2 * (3 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (8 ^ (2 * k + 1)))) 0

def c2Eta532NatHi : Nat :=
  let log27_20Hi := (List.range 5).foldl
    (fun acc k => acc + ((2 * (7 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (47 ^ (2 * k + 1))) + 1)) 0
  2 * log2NatHi + log27_20Hi + (((2209 * (7 ^ 11)) * certScale) / (11880 * (47 ^ 11)) + 1)

def c6Eta532NatHi : Nat := certScale / 1406250 + 1

def c3BoxBEta532_80 (i j : Nat) : Nat :=
  let D3 := 15360
  let I := 2400 + 34 * i
  let B1 := I + 34
  let J := 2400 + 34 * j
  let B2 := J + 34
  cond (Nat.ble i j)
    (cond (Nat.ble D3 (I + 2 * J)) 0
      (cond (and (Nat.ble (i + 1) j) (Nat.ble (B1 + 2 * B2) D3))
        (let numS := (289 * D3) * certScale
         (numS / (I * J * (D3 - I - J)) + 1) +
         (numS / (B1 * J * (D3 - B1 - J)) + 1) +
         (numS / (I * B2 * (D3 - I - B2)) + 1) +
         (numS / (B1 * B2 * (D3 - B1 - B2)) + 1))
        (let cap := 6480 - 17 * i
         let U := cond (Nat.ble B2 cap) B2 cap
         cond (Nat.ble U J) 0
           (let rem := D3 - (B1 + U)
            let V := cond (Nat.ble J rem) rem J
            cond (Nat.beq i j)
              (((D3 * (U - J) * (U - J)) * certScale) / (2 * I * J * V) + 1)
              (cond (Nat.ble (B1 + 2 * J) D3)
                (let c2 := 12960 - 34 * i - 17
                 let b22 := 2 * B2
                 let twoAvgU := cond (Nat.ble b22 c2) b22 c2
                 (((17 * D3 * (twoAvgU - 2 * J)) * certScale) / (I * J * V) + 1))
                (((34 * D3 * (U - J)) * certScale) / (I * J * V) + 1))))))
    0

def c3Eta532NatHi80 : Nat :=
  bTreeSum 7 (fun i => bTreeSum 8 (c3BoxBEta532_80 i) 0 160) 0 80

def c4BoxBEta532_28 (i j k : Nat) : Nat :=
  let D4 := 1792
  let A1 := 280 + 6 * i
  let B1 := A1 + 6
  let A2 := 280 + 6 * j
  let B2 := A2 + 6
  let A3 := 280 + 6 * k
  let B3 := A3 + 6
  cond (Nat.ble j k)
    (cond (Nat.ble D4 (A1 + A2 + 2 * A3)) 0
      (cond (and (Nat.ble (i + 1) j) (and (Nat.ble (j + 1) k) (Nat.ble (B1 + B2 + 2 * B3) D4)))
        (let numS := (27 * D4) * certScale
         sum2 (fun u1 =>
           sum2 (fun u2 =>
             sum2 (fun u3 =>
               numS / (u1 * u2 * u3 * (D4 - u1 - u2 - u3)) + 1) A3 B3) A2 B2) A1 B1)
        (let cap := 616 - 3 * (i + j)
         let U3 := cond (Nat.ble B3 cap) B3 cap
         cond (Nat.ble U3 A3) 0
           (let rem := D4 - (B1 + B2 + U3)
            let V4 := cond (Nat.ble A3 rem) rem A3
            let den := A1 * A2 * A3 * V4
            let Del := D4 - A1 - A2 - 2 * A3
            cond (and (Nat.beq i j) (Nat.beq j k))
              (let d := U3 - A3
               (((D4 * d * d * d) * certScale) / (6 * den) + 1))
              (cond (Nat.beq j k)
                (let d := U3 - A3
                 (((3 * D4 * d * d) * certScale) / den + 1))
                (cond (Nat.beq i j)
                  (let cMid := 616 - 3 * (i + j) - 3
                   let uMid := cond (Nat.ble B3 cMid) B3 cMid
                   let vBox := cond (Nat.ble (B1 + B2 + 2 * A3) D4) (216 * (uMid - A3)) (216 * (U3 - A3))
                   let vSimp := (Del * Del * Del) / 2
                   let vol12 := cond (Nat.ble vBox vSimp) vBox vSimp
                   (((D4 * vol12) * certScale) / (12 * den) + 1))
                  (let cMid := 616 - 3 * (i + j) - 3
                   let uMid := cond (Nat.ble B3 cMid) B3 cMid
                   let vBox := cond (Nat.ble (B1 + B2 + 2 * A3) D4) (432 * (uMid - A3)) (432 * (U3 - A3))
                   let vSimp := Del * Del * Del
                   let vol12 := cond (Nat.ble vBox vSimp) vBox vSimp
                   (((D4 * vol12) * certScale) / (12 * den) + 1))))))))
    0

def c4RowIJEta532_28 (i j : Nat) : Nat :=
  cond (Nat.ble i j)
    (cond (Nat.ble 1792 ((280 + 6 * i) + 3 * (280 + 6 * j))) 0
      (bTreeSum 6 (c4BoxBEta532_28 i j) 0 56))
    0

def c4Eta532NatHi28 : Nat :=
  bTreeSum 5 (fun i => bTreeSum 6 (c4RowIJEta532_28 i) 0 56) 0 28

def c5BoxBEta532_10 (i1 i2 i3 i4 : Nat) : Nat :=
  let D5 := 3200
  let A1 := 500 + 14 * i1
  let B1 := A1 + 14
  let A2 := 500 + 14 * i2
  let B2 := A2 + 14
  let A3 := 500 + 14 * i3
  let B3 := A3 + 14
  let A4 := 500 + 14 * i4
  let B4 := A4 + 14
  cond (Nat.ble i3 i4)
    (cond (Nat.ble D5 (A1 + A2 + A3 + 2 * A4)) 0
      (let cap := 850 - 7 * (i1 + i2 + i3)
       let U4 := cond (Nat.ble B4 cap) B4 cap
       cond (Nat.ble U4 A4) 0
         (cond (and (Nat.ble (i1 + 1) i2)
                 (and (Nat.ble (i2 + 1) i3)
                   (and (Nat.ble (i3 + 1) i4) (Nat.ble (B1 + B2 + B3 + 2 * B4) D5))))
           (let numS := (2401 * D5) * certScale
            sum2 (fun u1 =>
              sum2 (fun u2 =>
                sum2 (fun u3 =>
                  sum2 (fun u4 =>
                    numS / (u1 * u2 * u3 * u4 * (D5 - u1 - u2 - u3 - u4)) + 1)
                  A4 B4) A3 B3) A2 B2) A1 B1)
           (let mu24 := c5Mu24B i1 i2 i3 i4
            let rem := D5 - (B1 + B2 + B3 + U4)
            let V5 := cond (Nat.ble A4 rem) rem A4
            (((343 * D5 * (U4 - A4) * mu24) * certScale) / (3 * A1 * A2 * A3 * A4 * V5) + 1)))))
    0

def c5RowIJKEta532_10 (i1 i2 i3 : Nat) : Nat :=
  cond (Nat.ble i2 i3)
    (cond (Nat.ble 3200 ((500 + 14 * i1) + (500 + 14 * i2) + 3 * (500 + 14 * i3))) 0
      (bTreeSum 5 (c5BoxBEta532_10 i1 i2 i3) 0 30))
    0

def c5RowIJEta532_10 (i1 i2 : Nat) : Nat :=
  cond (Nat.ble i1 i2)
    (cond (Nat.ble 3200 ((500 + 14 * i1) + 4 * (500 + 14 * i2))) 0
      (bTreeSum 5 (c5RowIJKEta532_10 i1 i2) 0 20))
    0

def c5Eta532NatHi10 : Nat :=
  bTreeSum 4 (fun i1 => bTreeSum 5 (c5RowIJEta532_10 i1) 0 20) 0 10

theorem log11_5RatLo_ge_nat : ((log11_5NatLo : Nat) : Rat) / (certScale : Rat) ≤ log11_5RatLo := by
  unfold log11_5NatLo log11_5RatLo
  apply foldl_ge_nat_scale (List.range 12)
  · intro k _
    have hD : 0 < (2 * k + 1) * (8 ^ (2 * k + 1)) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 8))
    exact nat_floor_div_le_rat_div hD certScale_pos
  · norm_num

theorem c2Eta532RatUpper_le_nat :
    c2Eta532RatUpper ≤ ((c2Eta532NatHi : Nat) : Rat) / (certScale : Rat) := by
  unfold c2Eta532RatUpper c2Eta532NatHi
  dsimp only []
  have h2 : log2RatHi ≤ ((log2NatHi : Nat) : Rat) / (certScale : Rat) := log2RatHi_le_nat
  have h27 :
      (List.range 5).foldl
        (fun acc k =>
          acc + ((2 * (7 ^ (2 * k + 1)) : Nat) : Rat) /
            ((((2 * k + 1) * (47 ^ (2 * k + 1)) : Nat) : Rat))) 0 ≤
      (((List.range 5).foldl
        (fun acc k =>
          acc + ((2 * (7 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (47 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
        (certScale : Rat) := by
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 5)
    · intro k _ accR accN hacc
      have hD : 0 < (2 * k + 1) * (47 ^ (2 * k + 1)) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 47))
      have ht := rat_div_le_nat_ceil_div (A := 2 * (7 ^ (2 * k + 1))) hD certScale_pos
      have hadd :
          (((accN + ((2 * (7 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (47 ^ (2 * k + 1))) + 1) : Nat) : Rat)) /
            (certScale : Rat) =
          ((accN : Nat) : Rat) / (certScale : Rat) +
            ((((2 * (7 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (47 ^ (2 * k + 1))) + 1 : Nat) : Rat)) /
              (certScale : Rat) := by
        push_cast; exact add_div _ _ _
      linarith
    · norm_num
  have hremD : 0 < 11880 * (47 ^ 11) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide : 0 < 47))
  have hrem := rat_div_le_nat_ceil_div (A := 2209 * (7 ^ 11)) hremD certScale_pos
  have hsplit :
      (((2 * log2NatHi +
          (List.range 5).foldl
            (fun acc k =>
              acc + ((2 * (7 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (47 ^ (2 * k + 1))) + 1)) 0 +
          (((2209 * (7 ^ 11)) * certScale) / (11880 * (47 ^ 11)) + 1) : Nat) : Rat)) / (certScale : Rat) =
        2 * (((log2NatHi : Nat) : Rat) / (certScale : Rat)) +
        (((List.range 5).foldl
            (fun acc k =>
              acc + ((2 * (7 ^ (2 * k + 1)) * certScale) / ((2 * k + 1) * (47 ^ (2 * k + 1))) + 1)) 0 : Nat) : Rat) /
          (certScale : Rat) +
        (((((2209 * (7 ^ 11)) * certScale) / (11880 * (47 ^ 11)) + 1 : Nat) : Rat)) / (certScale : Rat) := by
    push_cast; ring
  linarith

theorem c6Eta532RatUpper_le_nat :
    c6Eta532RatUpper ≤ ((c6Eta532NatHi : Nat) : Rat) / (certScale : Rat) := by
  unfold c6Eta532RatUpper c6Eta532NatHi
  have h := rat_div_le_nat_ceil_div (A := 1) (D := 1406250) (by decide) certScale_pos
  simpa using h

lemma c3CellRatEta532_80_le_box (i j : Nat) (_hi : i < 80) (_hj : j < 160) :
    c3CellRatEta532 80 i j ≤ ((c3BoxBEta532_80 i j : Nat) : Rat) / (certScale : Rat) := by
  unfold c3CellRatEta532 c3BoxBEta532_80
  dsimp only []
  have h15360 : 192 * 80 = 15360 := by norm_num
  have h2400 : 30 * 80 = 2400 := by norm_num
  have h6480 : 81 * 80 = 6480 := by norm_num
  have h12960 : 162 * 80 = 12960 := by norm_num
  simp only [h15360, h2400, h6480, h12960]
  rw [cond_ble_eq_ite i j]
  by_cases hij : i ≤ j
  · have hnotlt : ¬ j < i := by omega
    rw [if_neg hnotlt, if_pos hij]
    rw [cond_ble_eq_ite 15360 ((2400 + 34 * i) + 2 * (2400 + 34 * j))]
    by_cases hg2 : (2400 + 34 * i) + 2 * (2400 + 34 * j) ≥ 15360
    · rw [if_pos hg2, if_pos hg2]; norm_num
    · rw [if_neg hg2, if_neg hg2]
      have hcond3 :
          cond (and (Nat.ble (i + 1) j) (Nat.ble ((2400 + 34 * i + 34) + 2 * (2400 + 34 * j + 34)) 15360)) =
            fun (t e : Nat) => if i < j ∧ (2400 + 34 * i + 34) + 2 * (2400 + 34 * j + 34) ≤ 15360 then t else e := by
        funext t e
        by_cases hc1 : i < j <;> by_cases hc2 : (2400 + 34 * i + 34) + 2 * (2400 + 34 * j + 34) ≤ 15360
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le hc2]; simp [hc1, hc2]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le hc2]; simp [hc1, hc2]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [hc1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [hc1]
      rw [congrFun (congrFun hcond3 _) _]
      by_cases hint : i < j ∧ (2400 + 34 * i + 34) + 2 * (2400 + 34 * j + 34) ≤ 15360
      · rw [if_pos hint, if_pos hint]
        let I := 2400 + 34 * i; let B1 := I + 34; let J := 2400 + 34 * j; let B2 := J + 34
        have hd1 : 0 < I * J * (15360 - I - J) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd2 : 0 < B1 * J * (15360 - B1 - J) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd3 : 0 < I * B2 * (15360 - I - B2) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        have hd4 : 0 < B1 * B2 * (15360 - B1 - B2) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        exact rat_four_div_le_nat_ceil_sum (A := 289 * 15360) hd1 hd2 hd3 hd4 certScale_pos
      · rw [if_neg hint, if_neg hint, cond_ble_min]
        let I := 2400 + 34 * i; let B1 := I + 34; let J := 2400 + 34 * j; let B2 := J + 34
        rw [cond_ble_eq_ite (min B2 (6480 - 17 * i)) J]
        by_cases hg3 : min B2 (6480 - 17 * i) ≤ J
        · rw [if_pos hg3, if_pos hg3]; norm_num
        · rw [if_neg hg3, if_neg hg3, cond_ble_max, cond_beq_eq_ite i j]
          let U' := min B2 (6480 - 17 * i)
          let V' := max J (15360 - (B1 + U'))
          have hJpos : 0 < J := by omega
          have hVpos : 0 < V' := lt_of_lt_of_le hJpos (Nat.le_max_left _ _)
          have hIJV : 0 < I * J * V' := Nat.mul_pos (Nat.mul_pos (by omega) hJpos) hVpos
          by_cases heq : i = j
          · rw [if_pos heq, if_pos heq]
            have h2IJV : 0 < 2 * I * J * V' := by
              have : 2 * I * J * V' = 2 * (I * J * V') := by ring
              rw [this]; exact Nat.mul_pos (by decide) hIJV
            exact rat_div_le_nat_ceil_div h2IJV certScale_pos
          · rw [if_neg heq, if_neg heq, cond_ble_eq_ite (B1 + 2 * J) 15360]
            by_cases hmid : B1 + 2 * J ≤ 15360
            · rw [if_pos hmid, if_pos hmid, cond_ble_min]
              exact rat_div_le_nat_ceil_div hIJV certScale_pos
            · rw [if_neg hmid, if_neg hmid]
              exact rat_div_le_nat_ceil_div hIJV certScale_pos
  · have hlt : j < i := by omega
    rw [if_pos hlt, if_neg hij]; norm_num

theorem c3Eta532RatUpper_80_le_nat :
    c3Eta532RatUpper 80 ≤ ((c3Eta532NatHi80 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c3Eta532NatHi80 =
        (List.range 80).foldl (fun acc1 i =>
          (List.range 160).foldl (fun acc2 j => acc2 + c3BoxBEta532_80 i j) acc1) 0 := by
    unfold c3Eta532NatHi80
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
  rw [hfoldEq]
  unfold c3Eta532RatUpper
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 80)
  · intro i hi acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 160)
    · intro j hj acc2R acc2N hacc2
      have hcell := c3CellRatEta532_80_le_box i j (List.mem_range.mp hi) (List.mem_range.mp hj)
      have hadd :
          (((acc2N + c3BoxBEta532_80 i j : Nat) : Rat)) / (certScale : Rat) =
            ((acc2N : Nat) : Rat) / (certScale : Rat) +
              ((c3BoxBEta532_80 i j : Nat) : Rat) / (certScale : Rat) := by
        push_cast; exact add_div _ _ _
      linarith
    · exact hacc1
  · norm_num

lemma c4CellRatEta532_28_le_box (i j k : Nat) (_hi : i < 28) (_hj : j < 56) (_hk : k < 56) :
    c4CellRatEta532 28 i j k ≤ ((c4BoxBEta532_28 i j k : Nat) : Rat) / (certScale : Rat) := by
  unfold c4CellRatEta532 c4BoxBEta532_28
  dsimp only []
  have h1792 : 64 * 28 = 1792 := by norm_num
  have h280 : 10 * 28 = 280 := by norm_num
  have h616 : 22 * 28 = 616 := by norm_num
  simp only [h1792, h280, h616]
  rw [cond_ble_eq_ite j k]
  by_cases hjk : j ≤ k
  · have hnotlt : ¬ k < j := by omega
    rw [if_neg hnotlt, if_pos hjk]
    let A1 := 280 + 6 * i; let B1 := A1 + 6
    let A2 := 280 + 6 * j; let B2 := A2 + 6
    let A3 := 280 + 6 * k; let B3 := A3 + 6
    rw [cond_ble_eq_ite 1792 (A1 + A2 + 2 * A3)]
    by_cases hg4 : A1 + A2 + 2 * A3 ≥ 1792
    · rw [if_pos hg4, if_pos hg4]; norm_num
    · rw [if_neg hg4, if_neg hg4]
      have hcondInt :
          cond (and (Nat.ble (i + 1) j) (and (Nat.ble (j + 1) k) (Nat.ble (B1 + B2 + 2 * B3) 1792))) =
            fun (t e : Nat) => if i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ 1792 then t else e := by
        funext t e
        by_cases c1 : i < j <;> by_cases c2 : j < k <;> by_cases c3 : B1 + B2 + 2 * B3 ≤ 1792
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le (by omega : j + 1 ≤ k), ble_true_of_le c3]; simp [c1, c2, c3]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_true_of_le (by omega : j + 1 ≤ k), ble_false_of_not_le c3]; simp [c1, c2, c3]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le (by omega : ¬ (j + 1 ≤ k))]; simp [c1, c2]
        · rw [ble_true_of_le (by omega : i + 1 ≤ j), ble_false_of_not_le (by omega : ¬ (j + 1 ≤ k))]; simp [c1, c2]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
        · rw [ble_false_of_not_le (by omega : ¬ (i + 1 ≤ j))]; simp [c1]
      rw [congrFun (congrFun hcondInt _) _]
      by_cases hint : i < j ∧ j < k ∧ B1 + B2 + 2 * B3 ≤ 1792
      · rw [if_pos hint, if_pos hint]
        rw [← foldl_range8_eq_sum2 (fun u1 u2 u3 => ((27 * 1792) * certScale) / (u1 * u2 * u3 * (1792 - u1 - u2 - u3)) + 1) A1 B1 A2 B2 A3 B3]
        apply foldl_vertex_le_nat_scale 8 (27 * 1792)
        intro m _
        have hu1 : (if m % 2 = 0 then A1 else B1) ≤ B1 := by
          split_ifs <;> dsimp [B1] <;> omega
        have hu2 : (if (m / 2) % 2 = 0 then A2 else B2) ≤ B2 := by
          split_ifs <;> dsimp [B2] <;> omega
        have hu3 : (if (m / 4) % 2 = 0 then A3 else B3) ≤ B3 := by
          split_ifs <;> dsimp [B3] <;> omega
        have hpos1 : 0 < (if m % 2 = 0 then A1 else B1) := by
          split_ifs <;> dsimp [A1, B1] <;> omega
        have hpos2 : 0 < (if (m / 2) % 2 = 0 then A2 else B2) := by
          split_ifs <;> dsimp [A2, B2] <;> omega
        have hpos3 : 0 < (if (m / 4) % 2 = 0 then A3 else B3) := by
          split_ifs <;> dsimp [A3, B3] <;> omega
        have hsum_lt :
            (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
              (if (m / 4) % 2 = 0 then A3 else B3) < 1792 := by
          calc (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                (if (m / 4) % 2 = 0 then A3 else B3)
              ≤ B1 + B2 + B3 := Nat.add_le_add (Nat.add_le_add hu1 hu2) hu3
            _ < 1792 := by dsimp [B1, B2, B3, A1, A2, A3] at hint ⊢; omega
        have hpos4 : 0 < 1792 - (if m % 2 = 0 then A1 else B1) - (if (m / 2) % 2 = 0 then A2 else B2) -
            (if (m / 4) % 2 = 0 then A3 else B3) := by
          rw [Nat.sub_sub, Nat.sub_sub]
          simp only [← Nat.add_assoc]
          exact Nat.sub_pos_of_lt hsum_lt
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpos1 hpos2) hpos3) hpos4
      · rw [if_neg hint, if_neg hint, cond_ble_min]
        let U3 := min B3 (616 - 3 * (i + j))
        rw [cond_ble_eq_ite U3 A3]
        by_cases hg5 : U3 ≤ A3
        · rw [if_pos hg5, if_pos hg5]; norm_num
        · rw [if_neg hg5, if_neg hg5, cond_ble_max]
          let V4 := max A3 (1792 - (B1 + B2 + U3))
          have hA3 : 0 < A3 := by dsimp [A3]; omega
          have hV4 : 0 < V4 := lt_of_lt_of_le hA3 (Nat.le_max_left _ _)
          have hden : 0 < A1 * A2 * A3 * V4 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by dsimp [A1]; omega) (by dsimp [A2]; omega)) hA3) hV4
          have h6den : 0 < 6 * (A1 * A2 * A3 * V4) := Nat.mul_pos (by decide) hden
          have h12den : 0 < 12 * (A1 * A2 * A3 * V4) := Nat.mul_pos (by decide) hden
          have hcondEq3 :
              cond (and (Nat.beq i j) (Nat.beq j k)) =
                fun (t e : Nat) => if i = j ∧ j = k then t else e := by
            funext t e
            by_cases e1 : i = j <;> by_cases e2 : j = k
            · rw [beq_true_of_eq e1, beq_true_of_eq e2]; simp [e1, e2]
            · rw [beq_true_of_eq e1, beq_false_of_ne e2]; simp [e1, e2]
            · rw [beq_false_of_ne e1]; simp [e1]
            · rw [beq_false_of_ne e1]; simp [e1]
          rw [congrFun (congrFun hcondEq3 _) _]
          by_cases he123 : i = j ∧ j = k
          · rw [if_pos he123, if_pos he123]
            exact rat_div_le_nat_ceil_div h6den certScale_pos
          · rw [if_neg he123, if_neg he123, cond_beq_eq_ite j k]
            by_cases he23 : j = k
            · rw [if_pos he23, if_pos he23]
              exact rat_div_le_nat_ceil_div hden certScale_pos
            · rw [if_neg he23, if_neg he23, cond_beq_eq_ite i j]
              simp only [cond_ble_min, cond_ble_eq_ite]
              by_cases he12 : i = j
              · rw [if_pos he12, if_pos he12]
                exact rat_div_le_nat_ceil_div h12den certScale_pos
              · rw [if_neg he12, if_neg he12]
                exact rat_div_le_nat_ceil_div h12den certScale_pos
  · have hlt : k < j := by omega
    rw [if_pos hlt, if_neg hjk]; norm_num

theorem c4Eta532RatUpper_28_le_nat :
    c4Eta532RatUpper 28 ≤ ((c4Eta532NatHi28 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c4Eta532NatHi28 =
        (List.range 28).foldl (fun acc1 i =>
          (List.range 56).foldl (fun acc2 j =>
            if j < i then acc2
            else if (280 + 6 * i) + 3 * (280 + 6 * j) ≥ 1792 then acc2
            else (List.range 56).foldl (fun acc3 k => acc3 + c4BoxBEta532_28 i j k) acc2
          ) acc1) 0 := by
    unfold c4Eta532NatHi28
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    apply foldl_congr_mem
    intro j _ acc2
    unfold c4RowIJEta532_28
    rw [cond_ble_eq_ite i j]
    by_cases hij : i ≤ j
    · have hnotlt : ¬ j < i := by omega
      rw [if_pos hij, if_neg hnotlt, cond_ble_eq_ite 1792 ((280 + 6 * i) + 3 * (280 + 6 * j))]
      by_cases hg2 : (280 + 6 * i) + 3 * (280 + 6 * j) ≥ 1792
      · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
      · rw [if_neg hg2, if_neg hg2, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    · have hlt : j < i := by omega
      rw [if_neg hij, if_pos hlt, Nat.add_zero]
  rw [hfoldEq]
  unfold c4Eta532RatUpper
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 28)
  · intro i hi acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 56)
    · intro j hj acc2R acc2N hacc2
      by_cases hjlt : j < i
      · rw [if_pos hjlt, if_pos hjlt]; exact hacc2
      · rw [if_neg hjlt, if_neg hjlt]
        have h1792 : 64 * 28 = 1792 := by norm_num
        have h280 : 10 * 28 = 280 := by norm_num
        simp only [h1792, h280]
        by_cases hg2 : (280 + 6 * i) + 3 * (280 + 6 * j) ≥ 1792
        · rw [if_pos hg2, if_pos hg2]; exact hacc2
        · rw [if_neg hg2, if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 56)
          · intro k hk acc3R acc3N hacc3
            have hcell := c4CellRatEta532_28_le_box i j k
              (List.mem_range.mp hi) (List.mem_range.mp hj) (List.mem_range.mp hk)
            have hadd :
                (((acc3N + c4BoxBEta532_28 i j k : Nat) : Rat)) / (certScale : Rat) =
                  ((acc3N : Nat) : Rat) / (certScale : Rat) +
                    ((c4BoxBEta532_28 i j k : Nat) : Rat) / (certScale : Rat) := by
              push_cast; exact add_div _ _ _
            linarith
          · exact hacc2
    · exact hacc1
  · norm_num

lemma c5CellRatEta532_10_le_box (i1 i2 i3 i4 : Nat)
    (_h1 : i1 < 10) (_h2 : i2 < 20) (_h3 : i3 < 20) (_h4 : i4 < 30) :
    c5CellRatEta532 10 i1 i2 i3 i4 ≤
      ((c5BoxBEta532_10 i1 i2 i3 i4 : Nat) : Rat) / (certScale : Rat) := by
  unfold c5CellRatEta532 c5BoxBEta532_10
  dsimp only []
  have h3200 : 320 * 10 = 3200 := by norm_num
  have h500 : 50 * 10 = 500 := by norm_num
  have h850 : 85 * 10 = 850 := by norm_num
  simp only [h3200, h500, h850]
  rw [cond_ble_eq_ite i3 i4]
  by_cases h34 : i3 ≤ i4
  · have hnotlt : ¬ i4 < i3 := by omega
    rw [if_neg hnotlt, if_pos h34]
    let A1 := 500 + 14 * i1; let B1 := A1 + 14
    let A2 := 500 + 14 * i2; let B2 := A2 + 14
    let A3 := 500 + 14 * i3; let B3 := A3 + 14
    let A4 := 500 + 14 * i4; let B4 := A4 + 14
    rw [cond_ble_eq_ite 3200 (A1 + A2 + A3 + 2 * A4)]
    by_cases hg5 : A1 + A2 + A3 + 2 * A4 ≥ 3200
    · rw [if_pos hg5, if_pos hg5]; norm_num
    · rw [if_neg hg5, if_neg hg5, cond_ble_min]
      let U4 := min B4 (850 - 7 * (i1 + i2 + i3))
      rw [cond_ble_eq_ite U4 A4]
      by_cases hg6 : U4 ≤ A4
      · rw [if_pos hg6, if_pos hg6]; norm_num
      · rw [if_neg hg6, if_neg hg6]
        have hcondInt :
            cond (and (Nat.ble (i1 + 1) i2)
              (and (Nat.ble (i2 + 1) i3)
                (and (Nat.ble (i3 + 1) i4) (Nat.ble (B1 + B2 + B3 + 2 * B4) 3200)))) =
              fun (t e : Nat) =>
                if i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ 3200 then t else e := by
          funext t e
          by_cases c1 : i1 < i2
          · rw [ble_true_of_le (by omega : i1 + 1 ≤ i2)]
            by_cases c2 : i2 < i3
            · rw [ble_true_of_le (by omega : i2 + 1 ≤ i3)]
              by_cases c3 : i3 < i4 <;> by_cases c4 : B1 + B2 + B3 + 2 * B4 ≤ 3200
              · rw [ble_true_of_le (by omega : i3 + 1 ≤ i4), ble_true_of_le c4]; simp [c1, c2, c3, c4]
              · rw [ble_true_of_le (by omega : i3 + 1 ≤ i4), ble_false_of_not_le c4]; simp [c1, c2, c3, c4]
              · rw [ble_false_of_not_le (by omega : ¬ (i3 + 1 ≤ i4))]; simp [c1, c2, c3]
              · rw [ble_false_of_not_le (by omega : ¬ (i3 + 1 ≤ i4))]; simp [c1, c2, c3]
            · rw [ble_false_of_not_le (by omega : ¬ (i2 + 1 ≤ i3))]; simp [c1, c2]
          · rw [ble_false_of_not_le (by omega : ¬ (i1 + 1 ≤ i2))]; simp [c1]
        rw [congrFun (congrFun hcondInt _) _]
        by_cases hint : i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ B1 + B2 + B3 + 2 * B4 ≤ 3200
        · rw [if_pos hint, if_pos hint]
          rw [← foldl_range16_eq_sum2 (fun u1 u2 u3 u4 => ((2401 * 3200) * certScale) / (u1 * u2 * u3 * u4 * (3200 - u1 - u2 - u3 - u4)) + 1) A1 B1 A2 B2 A3 B3 A4 B4]
          apply foldl_vertex_le_nat_scale 16 (2401 * 3200)
          intro m _
          have hu1 : (if m % 2 = 0 then A1 else B1) ≤ B1 := by
            split_ifs <;> dsimp [B1] <;> omega
          have hu2 : (if (m / 2) % 2 = 0 then A2 else B2) ≤ B2 := by
            split_ifs <;> dsimp [B2] <;> omega
          have hu3 : (if (m / 4) % 2 = 0 then A3 else B3) ≤ B3 := by
            split_ifs <;> dsimp [B3] <;> omega
          have hu4 : (if (m / 8) % 2 = 0 then A4 else B4) ≤ B4 := by
            split_ifs <;> dsimp [B4] <;> omega
          have hp1 : 0 < (if m % 2 = 0 then A1 else B1) := by
            split_ifs <;> dsimp [A1, B1] <;> omega
          have hp2 : 0 < (if (m / 2) % 2 = 0 then A2 else B2) := by
            split_ifs <;> dsimp [A2, B2] <;> omega
          have hp3 : 0 < (if (m / 4) % 2 = 0 then A3 else B3) := by
            split_ifs <;> dsimp [A3, B3] <;> omega
          have hp4 : 0 < (if (m / 8) % 2 = 0 then A4 else B4) := by
            split_ifs <;> dsimp [A4, B4] <;> omega
          have hsum_lt :
              (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                (if (m / 4) % 2 = 0 then A3 else B3) + (if (m / 8) % 2 = 0 then A4 else B4) < 3200 := by
            calc (if m % 2 = 0 then A1 else B1) + (if (m / 2) % 2 = 0 then A2 else B2) +
                  (if (m / 4) % 2 = 0 then A3 else B3) + (if (m / 8) % 2 = 0 then A4 else B4)
                ≤ B1 + B2 + B3 + B4 :=
                  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu1 hu2) hu3) hu4
              _ < 3200 := by dsimp [B1, B2, B3, B4, A1, A2, A3, A4] at hint ⊢; omega
          have hp5 : 0 < 3200 - (if m % 2 = 0 then A1 else B1) - (if (m / 2) % 2 = 0 then A2 else B2) -
              (if (m / 4) % 2 = 0 then A3 else B3) - (if (m / 8) % 2 = 0 then A4 else B4) := by
            rw [Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
            simp only [← Nat.add_assoc]
            exact Nat.sub_pos_of_lt hsum_lt
          exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3) hp4) hp5
        · rw [if_neg hint, if_neg hint, cond_ble_max, c5Mu24B_eq_ite]
          let V5 := max A4 (3200 - (B1 + B2 + B3 + U4))
          have hA4 : 0 < A4 := by dsimp [A4]; omega
          have hV5 : 0 < V5 := lt_of_lt_of_le hA4 (Nat.le_max_left _ _)
          have hden5 : 0 < 3 * A1 * A2 * A3 * A4 * V5 := by
            have : 3 * A1 * A2 * A3 * A4 * V5 = 3 * (A1 * A2 * A3 * A4 * V5) := by ring
            rw [this]
            exact Nat.mul_pos (by decide)
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by dsimp [A1]; omega)
                (by dsimp [A2]; omega)) (by dsimp [A3]; omega)) hA4) hV5)
          exact rat_div_le_nat_ceil_div hden5 certScale_pos
  · have hlt : i4 < i3 := by omega
    rw [if_pos hlt, if_neg h34]; norm_num

theorem c5Eta532RatUpper_10_le_nat :
    c5Eta532RatUpper 10 ≤ ((c5Eta532NatHi10 : Nat) : Rat) / (certScale : Rat) := by
  have hfoldEq :
      c5Eta532NatHi10 =
        (List.range 10).foldl (fun acc1 i1 =>
          (List.range 20).foldl (fun acc2 i2 =>
            if i2 < i1 then acc2
            else if (500 + 14 * i1) + 4 * (500 + 14 * i2) ≥ 3200 then acc2
            else (List.range 20).foldl (fun acc3 i3 =>
              if i3 < i2 then acc3
              else if (500 + 14 * i1) + (500 + 14 * i2) + 3 * (500 + 14 * i3) ≥ 3200 then acc3
              else (List.range 30).foldl (fun acc4 i4 => acc4 + c5BoxBEta532_10 i1 i2 i3 i4) acc3
            ) acc2
          ) acc1) 0 := by
    unfold c5Eta532NatHi10
    rw [bTreeSum_zero_eq_foldl]
    apply foldl_congr_mem
    intro i1 _ acc1
    rw [bTreeSum_zero_eq_foldl, ← foldl_add_shift]
    apply foldl_congr_mem
    intro i2 _ acc2
    unfold c5RowIJEta532_10
    rw [cond_ble_eq_ite i1 i2]
    by_cases h12 : i1 ≤ i2
    · have hnot12 : ¬ i2 < i1 := by omega
      rw [if_pos h12, if_neg hnot12, cond_ble_eq_ite 3200 ((500 + 14 * i1) + 4 * (500 + 14 * i2))]
      by_cases hg2 : (500 + 14 * i1) + 4 * (500 + 14 * i2) ≥ 3200
      · rw [if_pos hg2, if_pos hg2, Nat.add_zero]
      · rw [if_neg hg2, if_neg hg2, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
        apply foldl_congr_mem
        intro i3 _ acc3
        unfold c5RowIJKEta532_10
        rw [cond_ble_eq_ite i2 i3]
        by_cases h23 : i2 ≤ i3
        · have hnot23 : ¬ i3 < i2 := by omega
          rw [if_pos h23, if_neg hnot23,
              cond_ble_eq_ite 3200 ((500 + 14 * i1) + (500 + 14 * i2) + 3 * (500 + 14 * i3))]
          by_cases hg3 : (500 + 14 * i1) + (500 + 14 * i2) + 3 * (500 + 14 * i3) ≥ 3200
          · rw [if_pos hg3, if_pos hg3, Nat.add_zero]
          · rw [if_neg hg3, if_neg hg3, bTreeSum_zero_eq_foldl, ← foldl_add_shift]
        · have hlt23 : i3 < i2 := by omega
          rw [if_neg h23, if_pos hlt23, Nat.add_zero]
    · have hlt12 : i2 < i1 := by omega
      rw [if_neg h12, if_pos hlt12, Nat.add_zero]
  rw [hfoldEq]
  unfold c5Eta532RatUpper
  dsimp only []
  have h3200 : 320 * 10 = 3200 := by norm_num
  have h500 : 50 * 10 = 500 := by norm_num
  simp only [h3200, h500]
  apply foldl_le_nat_scale_gen (S := certScale) (List.range 10)
  · intro i1 hi1 acc1R acc1N hacc1
    apply foldl_le_nat_scale_gen (S := certScale) (List.range 20)
    · intro i2 hi2 acc2R acc2N hacc2
      by_cases h12 : i2 < i1
      · rw [if_pos h12, if_pos h12]; exact hacc2
      · rw [if_neg h12, if_neg h12]
        by_cases hg2 : (500 + 14 * i1) + 4 * (500 + 14 * i2) ≥ 3200
        · rw [if_pos hg2, if_pos hg2]; exact hacc2
        · rw [if_neg hg2, if_neg hg2]
          apply foldl_le_nat_scale_gen (S := certScale) (List.range 20)
          · intro i3 hi3 acc3R acc3N hacc3
            by_cases h23 : i3 < i2
            · rw [if_pos h23, if_pos h23]; exact hacc3
            · rw [if_neg h23, if_neg h23]
              by_cases hg3 : (500 + 14 * i1) + (500 + 14 * i2) + 3 * (500 + 14 * i3) ≥ 3200
              · rw [if_pos hg3, if_pos hg3]; exact hacc3
              · rw [if_neg hg3, if_neg hg3]
                apply foldl_le_nat_scale_gen (S := certScale) (List.range 30)
                · intro i4 hi4 acc4R acc4N hacc4
                  have hcell := c5CellRatEta532_10_le_box i1 i2 i3 i4
                    (List.mem_range.mp hi1) (List.mem_range.mp hi2)
                    (List.mem_range.mp hi3) (List.mem_range.mp hi4)
                  have hadd :
                      (((acc4N + c5BoxBEta532_10 i1 i2 i3 i4 : Nat) : Rat)) / (certScale : Rat) =
                        ((acc4N : Nat) : Rat) / (certScale : Rat) +
                          ((c5BoxBEta532_10 i1 i2 i3 i4 : Nat) : Rat) / (certScale : Rat) := by
                    push_cast; exact add_div _ _ _
                  linarith
                · exact hacc3
          · exact hacc2
    · exact hacc1
  · norm_num

set_option maxHeartbeats 16000000 in
theorem nat_cert_margin_10874_eta532 :
    4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi) < 4 * log11_5NatLo ∧
    0 < c2Eta532NatHi + c3Eta532NatHi80 ∧
    10874 * (c2Eta532NatHi + c3Eta532NatHi80) <
      10000 * (4 * log11_5NatLo - 4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi)) := by
  decide

/-- Global-Optimum `η = 5 / 32` (`(10, 28, 80)`) Pure-Kernel Rational Certificate:
    `(10874 / 10000 : Rat) < k23Eta532RatCert 10 28 80` (`+8.74%` spare margin, zero `native_decide`). -/
theorem ten_thousand_874_lt_k23Eta532RatCert_10_28_80 :
    (10874 / 10000 : Rat) < k23Eta532RatCert 10 28 80 := by
  unfold k23Eta532RatCert
  obtain ⟨hnum_lt, _, hmargin⟩ := nat_cert_margin_10874_eta532
  have hlog := log11_5RatLo_ge_nat
  have hc2 := c2Eta532RatUpper_le_nat
  have hc3 := c3Eta532RatUpper_80_le_nat
  have hc4 := c4Eta532RatUpper_28_le_nat
  have hc5 := c5Eta532RatUpper_10_le_nat
  have hc6 := c6Eta532RatUpper_le_nat
  have hden_pos : (0 : Rat) < c2Eta532RatUpper + c3Eta532RatUpper 80 :=
    add_pos_of_pos_of_nonneg c2Eta532RatUpper_pos (c3Eta532RatUpper_nonneg 80)
  have hnum_ge :
      (((4 * log11_5NatLo - 4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi) : Nat) : Rat)) /
          (certScale : Rat) ≤
        4 * log11_5RatLo - 4 * (c4Eta532RatUpper 28 + c5Eta532RatUpper 10 + c6Eta532RatUpper) := by
    have hsub :
        (((4 * log11_5NatLo - 4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi) : Nat) : Rat)) /
          (certScale : Rat) =
        4 * (((log11_5NatLo : Nat) : Rat) / (certScale : Rat)) -
          4 * (((c4Eta532NatHi28 : Nat) : Rat) / (certScale : Rat) +
               ((c5Eta532NatHi10 : Nat) : Rat) / (certScale : Rat) +
               ((c6Eta532NatHi : Nat) : Rat) / (certScale : Rat)) := by
      rw [Nat.cast_sub (le_of_lt hnum_lt)]
      push_cast
      ring
    linarith
  have hden_le :
      c2Eta532RatUpper + c3Eta532RatUpper 80 ≤
        (((c2Eta532NatHi + c3Eta532NatHi80 : Nat) : Rat)) / (certScale : Rat) := by
    have hadd :
        (((c2Eta532NatHi + c3Eta532NatHi80 : Nat) : Rat)) / (certScale : Rat) =
          ((c2Eta532NatHi : Nat) : Rat) / (certScale : Rat) +
            ((c3Eta532NatHi80 : Nat) : Rat) / (certScale : Rat) := by
      push_cast; exact add_div _ _ _
    linarith
  have hmarginQ :
      (10874 : Rat) * (((c2Eta532NatHi + c3Eta532NatHi80 : Nat) : Rat)) <
        (10000 : Rat) *
          (((4 * log11_5NatLo - 4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi) : Nat) : Rat)) := by
    exact_mod_cast hmargin
  have hS_pos : (0 : Rat) < (certScale : Rat) := certScale_rat_pos
  have hmargin_scaled :
      (10874 : Rat) * (c2Eta532RatUpper + c3Eta532RatUpper 80) <
        (10000 : Rat) *
          (4 * log11_5RatLo - 4 * (c4Eta532RatUpper 28 + c5Eta532RatUpper 10 + c6Eta532RatUpper)) := by
    have h1 : (10874 : Rat) * (c2Eta532RatUpper + c3Eta532RatUpper 80) ≤
        (10874 : Rat) * ((((c2Eta532NatHi + c3Eta532NatHi80 : Nat) : Rat)) / (certScale : Rat)) := by
      linarith
    have hdiv :
        (10874 : Rat) * (((c2Eta532NatHi + c3Eta532NatHi80 : Nat) : Rat)) / (certScale : Rat) <
          (10000 : Rat) *
            (((4 * log11_5NatLo - 4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi) : Nat) : Rat)) /
            (certScale : Rat) :=
      div_lt_div_of_pos_right hmarginQ hS_pos
    have eqL :
        (10874 : Rat) * ((((c2Eta532NatHi + c3Eta532NatHi80 : Nat) : Rat)) / (certScale : Rat)) =
          (10874 : Rat) * (((c2Eta532NatHi + c3Eta532NatHi80 : Nat) : Rat)) / (certScale : Rat) := by
      ring
    have eqR :
        (10000 : Rat) *
          ((((4 * log11_5NatLo - 4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi) : Nat) : Rat)) /
            (certScale : Rat)) =
          (10000 : Rat) *
            (((4 * log11_5NatLo - 4 * (c4Eta532NatHi28 + c5Eta532NatHi10 + c6Eta532NatHi) : Nat) : Rat)) /
            (certScale : Rat) := by
      ring
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : Rat) < 10000) hden_pos]
  linarith

/-! #### De-Opaqued End-to-End Literal `Mathlib` Binary Goldbach Reduction at `η = 5 / 32` -/

/-- Concrete `⌈(2N)^{5/32}⌉`-rough sifted Goldbach counts at `η = 5 / 32`. -/
def siftedRoughGoldbachCountEta532 (twoN : Nat) : Real :=
  ((siftedRoughSet twoN (ceilFiveThirtySecondsPow twoN)).card : Real)

def omega23GoldbachCountEta532 (twoN : Nat) : Real :=
  ((omega23RoughSet twoN (ceilFiveThirtySecondsPow twoN)).card : Real)

def omega456GoldbachCountEta532 (twoN : Nat) : Real :=
  ((omega456RoughSet twoN (ceilFiveThirtySecondsPow twoN)).card : Real)

/-- De-Opaqued Atomic Classical ZFC Sieve Bounds at `η = 5 / 32` (`s_0 = 16 / 5`, `4 * log(11/5)`
    lower sieve and Motohashi `4x` upper sieve on `Ω ∈ {4, 5, 6}`). Note that no `hl_pos` field
    is needed because `hlPrimeScale_pos` proves `0 < hlPrimeScale (2 * N)` unconditionally in the kernel. -/
structure ZfcAtomicSieveBoundsAtEta532 (M5 M4 : Nat) : Prop where
  iwaniec_linear_sieve_lb :
    ∀ eps : Real, 0 < eps → ∃ N1 : Nat, ∀ N ≥ N1,
      siftedRoughGoldbachCountEta532 (2 * N) ≥
        (4 * (log11_5RatLo : Real) - eps) * hlPrimeScale (2 * N)
  motohashi_omega456_sieve_ub :
    ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
      omega456GoldbachCountEta532 (2 * N) ≤
        (4 * ((c4Eta532RatUpper M4 + c5Eta532RatUpper M5 + c6Eta532RatUpper : Rat) : Real) + eps)
          * hlPrimeScale (2 * N)

/-- One-sided `(Ω = 2, 3)` upper bound at `η = 5 / 32` with multiplier `K23`. -/
def OneSidedOmega23UpperBoundEta532 (M3 : Nat) (K23 : Real) : Prop :=
  ∀ eps : Real, 0 < eps → ∃ N2 : Nat, ∀ N ≥ N2,
    omega23GoldbachCountEta532 (2 * N) ≤
      (K23 * ((c2Eta532RatUpper + c3Eta532RatUpper M3 : Rat) : Real) + eps) * hlPrimeScale (2 * N)

/-- End-to-End De-Opaqued ZFC Reduction at `η = 5 / 32` (`Ω ≤ 6`) to Literal `Mathlib` Binary
    Goldbach (`Nat.Prime`) for any `(M5, M4, M3)` with `K23 < k23Eta532RatCert M5 M4 M3`,
    discharging `0 < hlPrimeScale (2 * N)` unconditionally via `hlPrimeScale_pos`. -/
theorem zfc_binary_goldbach_large_even_of_eta532_atomic_sieves_and_omega23
    {M5 M4 M3 : Nat}
    (hatom : ZfcAtomicSieveBoundsAtEta532 M5 M4)
    {K23 : Real}
    (hK : K23 < ((k23Eta532RatCert M5 M4 M3 : Rat) : Real))
    (hub : OneSidedOmega23UpperBoundEta532 M3 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hden_pos : (0 : Real) < ((c2Eta532RatUpper + c3Eta532RatUpper M3 : Rat) : Real) :=
    c23Eta532RatUpper_real_pos M3
  let D : Real := ((c2Eta532RatUpper + c3Eta532RatUpper M3 : Rat) : Real)
  let Num : Real :=
    4 * (log11_5RatLo : Real) -
      4 * ((c4Eta532RatUpper M4 + c5Eta532RatUpper M5 + c6Eta532RatUpper : Rat) : Real)
  have hCertEq : ((k23Eta532RatCert M5 M4 M3 : Rat) : Real) = Num / D := by
    dsimp [k23Eta532RatCert, Num, D]; push_cast; ring
  rw [hCertEq] at hK
  have hMargin : 0 < Num - K23 * D := by
    have h1 : K23 * D < (Num / D) * D := mul_lt_mul_of_pos_right hK hden_pos
    rw [div_mul_cancel₀ Num (ne_of_gt hden_pos)] at h1
    linarith
  let eps : Real := (Num - K23 * D) / 6
  have heps : 0 < eps := div_pos hMargin (by norm_num)
  obtain ⟨N1, hlb⟩ := hatom.iwaniec_linear_sieve_lb eps heps
  obtain ⟨N2, hub456⟩ := hatom.motohashi_omega456_sieve_ub eps heps
  obtain ⟨N3, hub23⟩ := hub eps heps
  refine ⟨max 1 (max N1 (max N2 N3)), ?_⟩
  intro N hN
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN123 : N ≥ max N1 (max N2 N3) := le_trans (le_max_right _ _) hN
  have hN1 : N ≥ N1 := le_trans (le_max_left _ _) hN123
  have hN23 : N ≥ max N2 N3 := le_trans (le_max_right _ _) hN123
  have hN2 : N ≥ N2 := le_trans (le_max_left _ _) hN23
  have hN3 : N ≥ N3 := le_trans (le_max_right _ _) hN23
  have h2N : 2 ≤ 2 * N := by omega
  have hpart :
      goldbachPrimeCount (2 * N) ≥
        siftedRoughGoldbachCountEta532 (2 * N) -
          omega23GoldbachCountEta532 (2 * N) -
          omega456GoldbachCountEta532 (2 * N) := by
    unfold goldbachPrimeCount siftedRoughGoldbachCountEta532
      omega23GoldbachCountEta532 omega456GoldbachCountEta532
    exact fullGoldbachPrimeSet_real_lb_at_eta532 h2N
  have hposHL : 0 < hlPrimeScale (2 * N) := hlPrimeScale_pos h2N
  have h1 := hlb N hN1
  have h456 := hub456 N hN2
  have h23 : omega23GoldbachCountEta532 (2 * N) ≤ (K23 * D + eps) * hlPrimeScale (2 * N) :=
    hub23 N hN3
  have halg :
      (4 * (log11_5RatLo : Real) - eps) * hlPrimeScale (2 * N) -
        (K23 * D + eps) * hlPrimeScale (2 * N) -
        (4 * ((c4Eta532RatUpper M4 + c5Eta532RatUpper M5 + c6Eta532RatUpper : Rat) : Real) + eps) *
          hlPrimeScale (2 * N) =
      ((Num - K23 * D) / 2) * hlPrimeScale (2 * N) := by
    dsimp [Num, eps]
    ring
  have hpos_half : 0 < ((Num - K23 * D) / 2) * hlPrimeScale (2 * N) :=
    mul_pos (div_pos hMargin (by norm_num)) hposHL
  have hcard_pos : 0 < goldbachPrimeCount (2 * N) := by linarith
  exact exists_goldbach_prime_pair_of_card_pos hcard_pos

/-- Global-Optimum (`η = 5 / 32`, `(10, 28, 80)`) Pure-Constant (`1.0874`, `+8.74%` spare margin)
    De-Opaqued Literal `Mathlib` Binary Goldbach Theorem (zero `opaque`, zero `native_decide`). -/
theorem zfc_binary_goldbach_large_even_of_eta532_K23_le_10874_div_10000
    (hatom : ZfcAtomicSieveBoundsAtEta532 10 28)
    {K23 : Real}
    (hK : K23 ≤ (10874 / 10000 : Real))
    (hub : OneSidedOmega23UpperBoundEta532 80 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N := by
  have hcert : ((10874 / 10000 : Rat) : Real) < ((k23Eta532RatCert 10 28 80 : Rat) : Real) := by
    exact_mod_cast ten_thousand_874_lt_k23Eta532RatCert_10_28_80
  have hK' : K23 < ((k23Eta532RatCert 10 28 80 : Rat) : Real) := by
    push_cast at hcert
    linarith
  exact zfc_binary_goldbach_large_even_of_eta532_atomic_sieves_and_omega23 hatom hK' hub

/-- Clean `1.0850` (`+8.50%` spare margin) De-Opaqued Literal `Mathlib` Binary Goldbach Corollary
    at `η = 5 / 32`. -/
theorem zfc_binary_goldbach_large_even_of_eta532_K23_le_10850_div_10000
    (hatom : ZfcAtomicSieveBoundsAtEta532 10 28)
    {K23 : Real}
    (hK : K23 ≤ (10850 / 10000 : Real))
    (hub : OneSidedOmega23UpperBoundEta532 80 K23) :
    ∃ N_star : Nat, ∀ N ≥ N_star,
      ∃ p1 p2 : Nat, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 + p2 = 2 * N :=
  zfc_binary_goldbach_large_even_of_eta532_K23_le_10874_div_10000 hatom (by linarith) hub

end GoldbachZfcReduction

