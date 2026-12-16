/-
Module 23: Coherent Top-Shell (`2R ≤ H`) Sparse Farey Bilinear Dispersion, Exact `U`-Rough Triprime
Gap-Band Dichotomy & Sub-Pre-Sieve Decoupling Attenuation, and Complete 2D `intervalIntegral`
Calculus Bridge for Boundary-Clipped Simplex Cells of `Δ_3(3/20)`
Formalizes in the Lean 4 v4.15.0 + Mathlib4 kernel with zero placeholders and zero `native_decide`:
  1. Direction 1 (Top-Shell `2R ≤ H` Coherent Cross-Row Bilinear Dispersion):
       `coprime_scaled_farey_collision_eq_den` (`m1*a1/q1 ≡ m2*a2/q2 (mod 1)` forces `q1 = q2`),
       `same_den_farey_window_unique_num` (`q < H` forces `a1 = a2`) and
       `same_den_farey_window_num_gap_le_one` (`q ≤ H` forces `|a1 - a2| ≤ 1`),
       `disjoint_fiber_sum_sq_le_card_mul`, and `coherent_top_shell_bilinear_sub_floor`.
  2. Direction 2 (`U`-Rough Triprime Gap-Band Dichotomy & Sub-Pre-Sieve Decoupling):
       `K_UV_rough_triprime_gap_band_pos` and `K_UV_rough_triprime_dichotomy`
       (`K_UV U V Y (q1 * q2 * q3) = if q1 * q2 ≤ V then 0 else log(q1 * q2 * q3)` for all primes
       `U < q1 < q2 ≤ V` and `q3 > Y ≥ V` with `q1 * q2 ≤ Y`), plus
       `sub_presieve_decoupling_skew_attenuation` (`θ_U^(2n) / (2n) < 1 / (2n)` for `0 < θ_U < 1`).
  3. Direction 3 (Complete 2D `intervalIntegral` Calculus Bridge for Boundary-Clipped Cells):
       `pointwise_c3_simplex_integrand_le_inv_box`, `intervalIntegral_2d_diagonal_triangle_le`,
       `intervalIntegral_2d_top_wall_midpoint_trapezoid_le`, and
       `intervalIntegral_2d_top_wall_clipped_box_le`, completing the real-measure integral proof of
       all boundary branches of `c3CellRatEta320`.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import GoldbachZfcReduction.CompositeKernel
import GoldbachZfcReduction.UniversalZeroCone
import GoldbachZfcReduction.PresieveRankBarrierAnd16x128Cert
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert
import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert

open scoped BigOperators
open ArithmeticFunction

namespace GoldbachZfcReduction

/-! ### Part 1: Coherent Top-Shell (`2R ≤ H`) Cross-Row Bilinear Dispersion -/

/-- Coprime-Scaled Farey Frequency Collision Denominator Uniqueness (`Paper 7` Theorem 1.5(i)):
    Whenever `m1 * a1 / q1` and `m2 * a2 / q2` differ by an integer `l` and `gcd(m_i, q_i) = 1`,
    `gcd(a_i, q_i) = 1` (`q_i > 0`), Euclid's lemma forces `q1 = q2`. -/
theorem coprime_scaled_farey_collision_eq_den
    {m1 a1 q1 m2 a2 q2 : Nat} {l : Int}
    (hm1 : Nat.Coprime m1 q1) (ha1 : Nat.Coprime a1 q1)
    (hm2 : Nat.Coprime m2 q2) (ha2 : Nat.Coprime a2 q2)
    (hcong : ((m1 * a1 * q2 : Nat) : Int) - ((m2 * a2 * q1 : Nat) : Int) =
      l * ((q1 * q2 : Nat) : Int)) :
    q1 = q2 := by
  have hdvd1Z : (q1 : Int) ∣ ((m1 * a1 * q2 : Nat) : Int) := by
    refine ⟨l * (q2 : Int) + ((m2 * a2 : Nat) : Int), ?_⟩
    push_cast at hcong ⊢
    linarith
  have hdvd1 : q1 ∣ m1 * (a1 * q2) := by
    rw [← mul_assoc]
    exact Int.natCast_dvd_natCast.mp hdvd1Z
  have hq12 : q1 ∣ q2 :=
    ha1.symm.dvd_of_dvd_mul_left (hm1.symm.dvd_of_dvd_mul_left hdvd1)
  have hdvd2Z : (q2 : Int) ∣ ((m2 * a2 * q1 : Nat) : Int) := by
    refine ⟨((m1 * a1 : Nat) : Int) - l * (q1 : Int), ?_⟩
    push_cast at hcong ⊢
    linarith
  have hdvd2 : q2 ∣ m2 * (a2 * q1) := by
    rw [← mul_assoc]
    exact Int.natCast_dvd_natCast.mp hdvd2Z
  have hq21 : q2 ∣ q1 :=
    ha2.symm.dvd_of_dvd_mul_left (hm2.symm.dvd_of_dvd_mul_left hdvd2)
  exact Nat.dvd_antisymm hq12 hq21

/-- Inside an interval of width `1 / H`, any two fractions `a1 / q` and `a2 / q` with the same
    denominator `0 < q < H` must have `a1 = a2` (at most one fraction per denominator `< H`). -/
theorem same_den_farey_window_unique_num
    {a1 a2 q : Nat} {H : Real}
    (hq : 0 < q) (hqH : (q : Real) < H)
    (hwin : |(a1 : Real) / (q : Real) - (a2 : Real) / (q : Real)| ≤ (1 : Real) / H) :
    a1 = a2 := by
  have hqR : (0 : Real) < (q : Real) := Nat.cast_pos.mpr hq
  have hHR : (0 : Real) < H := lt_trans hqR hqH
  have hdiff : |(a1 : Real) - (a2 : Real)| / (q : Real) ≤ (1 : Real) / H := by
    have hsub : (a1 : Real) / (q : Real) - (a2 : Real) / (q : Real) =
        ((a1 : Real) - (a2 : Real)) / (q : Real) := by ring
    rw [hsub, abs_div, abs_of_pos hqR] at hwin
    exact hwin
  have hmul : |(a1 : Real) - (a2 : Real)| ≤ (q : Real) / H := by
    rwa [div_le_div_iff₀ hqR hHR, one_mul, ← le_div_iff₀ hHR] at hdiff
  have hlt1 : (q : Real) / H < 1 := (div_lt_one hHR).mpr hqH
  have habs_lt : |(a1 : Real) - (a2 : Real)| < 1 := lt_of_le_of_lt hmul hlt1
  rw [abs_lt] at habs_lt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (a1 : Real) + 1 ≤ (a2 : Real) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith
  · have hle : (a2 : Real) + 1 ≤ (a1 : Real) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    linarith

/-- At the top boundary `0 < q ≤ H`, any two fractions `a1 / q` and `a2 / q` inside an interval
    of width `1 / H` satisfy `|(a1 : Real) - (a2 : Real)| ≤ 1` (at most `2` numerators). -/
theorem same_den_farey_window_num_gap_le_one
    {a1 a2 q : Nat} {H : Real}
    (hq : 0 < q) (hqH : (q : Real) ≤ H)
    (hwin : |(a1 : Real) / (q : Real) - (a2 : Real) / (q : Real)| ≤ (1 : Real) / H) :
    |(a1 : Real) - (a2 : Real)| ≤ 1 := by
  have hqR : (0 : Real) < (q : Real) := Nat.cast_pos.mpr hq
  have hHR : (0 : Real) < H := lt_of_lt_of_le hqR hqH
  have hdiff : |(a1 : Real) - (a2 : Real)| / (q : Real) ≤ (1 : Real) / H := by
    have hsub : (a1 : Real) / (q : Real) - (a2 : Real) / (q : Real) =
        ((a1 : Real) - (a2 : Real)) / (q : Real) := by ring
    rw [hsub, abs_div, abs_of_pos hqR] at hwin
    exact hwin
  have hmul : |(a1 : Real) - (a2 : Real)| ≤ (q : Real) / H := by
    rwa [div_le_div_iff₀ hqR hHR, one_mul, ← le_div_iff₀ hHR] at hdiff
  have hle1 : (q : Real) / H ≤ 1 := (div_le_one hHR).mpr hqH
  linarith

/-- Pairwise-disjoint fiber Cauchy-Schwarz bound:
    If `Ξ` indexes pairwise disjoint fibers `fiber ξ ⊆ S` each of cardinality `≤ μMax`, then
    `∑_{ξ ∈ Ξ} (∑_{p ∈ fiber ξ} w p)^2 ≤ μMax * ∑_{p ∈ S} (w p)^2`. -/
theorem disjoint_fiber_sum_sq_le_card_mul
    {α β : Type*} [DecidableEq β]
    (Ξ : Finset α) (S : Finset β) (fiber : α → Finset β) (w : β → Real) {μMax : Nat}
    (hsub : ∀ ξ ∈ Ξ, fiber ξ ⊆ S)
    (hdisj : (Ξ : Set α).PairwiseDisjoint fiber)
    (hcard : ∀ ξ ∈ Ξ, (fiber ξ).card ≤ μMax) :
    (∑ ξ ∈ Ξ, (∑ p ∈ fiber ξ, w p) ^ 2) ≤ (μMax : Real) * (∑ p ∈ S, (w p) ^ 2) := by
  have hfiber_cs : ∀ ξ ∈ Ξ,
      (∑ p ∈ fiber ξ, w p) ^ 2 ≤ (μMax : Real) * (∑ p ∈ fiber ξ, (w p) ^ 2) := by
    intro ξ hξ
    have h1 : (∑ p ∈ fiber ξ, w p * 1) ^ 2 ≤
        (∑ p ∈ fiber ξ, (w p) ^ 2) * (∑ _p ∈ fiber ξ, (1 : Real) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (fiber ξ) w (fun _ => 1)
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h1
    have hc : ((fiber ξ).card : Real) ≤ (μMax : Real) := by exact_mod_cast (hcard ξ hξ)
    have hnn : 0 ≤ ∑ p ∈ fiber ξ, (w p) ^ 2 := Finset.sum_nonneg (fun p _ => sq_nonneg (w p))
    have h2 : (∑ p ∈ fiber ξ, (w p) ^ 2) * ((fiber ξ).card : Real) ≤
        (∑ p ∈ fiber ξ, (w p) ^ 2) * (μMax : Real) :=
      mul_le_mul_of_nonneg_left hc hnn
    linarith
  calc (∑ ξ ∈ Ξ, (∑ p ∈ fiber ξ, w p) ^ 2)
      ≤ ∑ ξ ∈ Ξ, (μMax : Real) * (∑ p ∈ fiber ξ, (w p) ^ 2) := Finset.sum_le_sum hfiber_cs
    _ = (μMax : Real) * (∑ ξ ∈ Ξ, ∑ p ∈ fiber ξ, (w p) ^ 2) := by rw [← Finset.mul_sum]
    _ = (μMax : Real) * (∑ p ∈ Ξ.biUnion fiber, (w p) ^ 2) := by
        rw [Finset.sum_biUnion hdisj]
    _ ≤ (μMax : Real) * (∑ p ∈ S, (w p) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg μMax)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨ξ, hξ, hpξ⟩
          exact hsub ξ hξ hpξ
        · intro p _ _; exact sq_nonneg (w p)

/-- Coherent Top-Shell (`2R ≤ H`) Cross-Row Bilinear Sub-Floor Theorem (`Paper 7` Theorem 1.5(i)):
    Combining disjoint-fiber collision multiplicity `≤ μMax`, tensor norm factorization
    `∑_{r, m} (u_r * α_m)^2 = (∑_r u_r^2) * (∑_m α_m^2)`, and the additive large-sieve factor
    `lsFactor = K - 1 + 4 * R^2`, any top-shell configuration with `μMax * lsFactor < M * K`
    strictly beats the black-box unexpanded floor `M * K * normU2 * normA2 * normB2`. -/
theorem coherent_top_shell_bilinear_sub_floor
    {ρ ι α : Type*} [DecidableEq ρ] [DecidableEq ι]
    (Rwin : Finset ρ) (SM : Finset ι) (Ξ : Finset α)
    (fiber : α → Finset (ρ × ι))
    (u : ρ → Real) (aVec : ι → Real)
    {μMax M K : Nat} {lsFactor normB2 winEnergy : Real}
    (hsub : ∀ ξ ∈ Ξ, fiber ξ ⊆ Rwin ×ˢ SM)
    (hdisj : (Ξ : Set α).PairwiseDisjoint fiber)
    (hcard : ∀ ξ ∈ Ξ, (fiber ξ).card ≤ μMax)
    (hls_nn : 0 ≤ lsFactor)
    (hU_pos : 0 < ∑ r ∈ Rwin, (u r) ^ 2)
    (hA_pos : 0 < ∑ m ∈ SM, (aVec m) ^ 2)
    (hB_pos : 0 < normB2)
    (hLS : winEnergy ≤
      normB2 * lsFactor * (∑ ξ ∈ Ξ, (∑ p ∈ fiber ξ, u p.1 * aVec p.2) ^ 2))
    (hsubFloor : (μMax : Real) * lsFactor < ((M * K : Nat) : Real)) :
    winEnergy <
      ((M * K : Nat) : Real) * (∑ r ∈ Rwin, (u r) ^ 2) * (∑ m ∈ SM, (aVec m) ^ 2) * normB2 := by
  have hfib := disjoint_fiber_sum_sq_le_card_mul Ξ (Rwin ×ˢ SM) fiber
    (fun p => u p.1 * aVec p.2) hsub hdisj hcard
  have hprod_eq :
      (∑ p ∈ Rwin ×ˢ SM, (u p.1 * aVec p.2) ^ 2) =
        (∑ r ∈ Rwin, (u r) ^ 2) * (∑ m ∈ SM, (aVec m) ^ 2) := by
    rw [Finset.sum_product]
    have h1 : ∀ r ∈ Rwin,
        (∑ m ∈ SM, (u r * aVec m) ^ 2) = (u r) ^ 2 * (∑ m ∈ SM, (aVec m) ^ 2) := by
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  rw [hprod_eq] at hfib
  have hBL_nn : 0 ≤ normB2 * lsFactor := mul_nonneg (le_of_lt hB_pos) hls_nn
  have hstep1 : winEnergy ≤
      (normB2 * lsFactor) *
        ((μMax : Real) * ((∑ r ∈ Rwin, (u r) ^ 2) * (∑ m ∈ SM, (aVec m) ^ 2))) :=
    le_trans hLS (mul_le_mul_of_nonneg_left hfib hBL_nn)
  have hUAB_pos : 0 < (∑ r ∈ Rwin, (u r) ^ 2) * (∑ m ∈ SM, (aVec m) ^ 2) * normB2 :=
    mul_pos (mul_pos hU_pos hA_pos) hB_pos
  have hlt :
      ((μMax : Real) * lsFactor) *
        ((∑ r ∈ Rwin, (u r) ^ 2) * (∑ m ∈ SM, (aVec m) ^ 2) * normB2) <
      ((M * K : Nat) : Real) *
        ((∑ r ∈ Rwin, (u r) ^ 2) * (∑ m ∈ SM, (aVec m) ^ 2) * normB2) :=
    mul_lt_mul_of_pos_right hsubFloor hUAB_pos
  linarith

/-! ### Part 2: Exact `U`-Rough Triprime Gap-Band Dichotomy & Sub-Pre-Sieve Decoupling -/

/-- Extension of `properDivisors_mul_prime_filter_gt` to `m' ≤ Y < q` (inclusive of `m' = Y`). -/
lemma properDivisors_mul_prime_filter_gt_of_le {Y m' q : Nat}
    (hm'0 : 0 < m') (hY : m' ≤ Y) (hq : Nat.Prime q) (hYq : Y < q) :
    (m' * q).properDivisors.filter (fun d => Y < d) =
      m'.properDivisors.image (fun d' => d' * q) := by
  have hq0 : 0 < q := hq.pos
  have hm'q : m' < q := lt_of_le_of_lt hY hYq
  ext d
  simp only [Finset.mem_filter, Nat.mem_properDivisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hdvd, hlt⟩, hYd⟩
    have hq_dvd_d : q ∣ d := by
      by_contra hnq
      have hcop : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hnq).symm
      have hd_m' : d ∣ m' := hcop.dvd_of_dvd_mul_right hdvd
      have hd_le : d ≤ m' := Nat.le_of_dvd hm'0 hd_m'
      omega
    obtain ⟨d', hd'eq⟩ := hq_dvd_d
    refine ⟨d', ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have h1 : m' * q = (d' * c) * q := by rw [hc, hd'eq]; ring
      exact Nat.eq_of_mul_eq_mul_right hq0 h1
    · have h1 : d' * q < m' * q := by rw [mul_comm d' q, ← hd'eq]; exact hlt
      exact lt_of_mul_lt_mul_right h1 (Nat.zero_le q)
    · rw [hd'eq, mul_comm]
  · rintro ⟨d', ⟨hd'dvd, hd'lt⟩, rfl⟩
    have hd'0 : 0 < d' := Nat.pos_of_dvd_of_pos hd'dvd hm'0
    refine ⟨⟨mul_dvd_mul_right hd'dvd q, Nat.mul_lt_mul_of_pos_right hd'lt hq0⟩, ?_⟩
    have hq_le : q ≤ d' * q := Nat.le_mul_of_pos_left q hd'0
    omega

/-- Exact evaluation of `superYProperSum Y (m' * q)` for any non-prime-power `1 < m' ≤ Y < q`. -/
lemma superYProperSum_of_le_Y {Y m' q : Nat}
    (hm'1 : 1 < m') (hnotpp : ¬ IsPrimePow m') (hY : m' ≤ Y)
    (hq : Nat.Prime q) (hYq : Y < q) :
    superYProperSum Y (m' * q) =
      -(moebius m' : Real) * Real.log ((m' * q : Nat) : Real) := by
  have hvon := sum_moebius_mul_log_eq_zero_of_not_isPrimePow hnotpp
  have hm'0 : 0 < m' := by omega
  have hm'q : m' < q := lt_of_le_of_lt hY hYq
  unfold superYProperSum
  rw [properDivisors_mul_prime_filter_gt_of_le hm'0 hY hq hYq]
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h)]
  have hcongr : ∑ d' ∈ m'.properDivisors,
      (moebius (d' * q) : Real) * Real.log ((d' * q : Nat) : Real) =
      ∑ d' ∈ m'.properDivisors,
        (-(moebius d' : Real)) * (Real.log (d' : Real) + Real.log (q : Real)) := by
    apply Finset.sum_congr rfl
    intro d' hd'
    have hd'dvd : d' ∣ m' := (Nat.mem_properDivisors.mp hd').1
    have hd'0 : (d' : Real) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd'dvd hm'0).ne'
    have hq0 : (q : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    rw [moebius_mul_prime_of_dvd_lt hm'0 hd'dvd hq hm'q, Nat.cast_mul, Real.log_mul hd'0 hq0]
    push_cast
    ring
  rw [hcongr]
  have hdiv_ins : insert m' m'.properDivisors = m'.divisors :=
    Nat.insert_self_properDivisors hm'0.ne'
  have hnot_mem : m' ∉ m'.properDivisors := fun h => (lt_irrefl m') (Nat.mem_properDivisors.mp h).2
  have hmu_zero : ∑ d ∈ m'.divisors, (moebius d : Real) = 0 := by
    have hz := sum_moebius_divisors m'
    have hne1 : m' ≠ 1 := by omega
    rw [if_neg hne1] at hz
    exact_mod_cast hz
  have hfull : ∑ d' ∈ m'.divisors,
      (-(moebius d' : Real)) * (Real.log (d' : Real) + Real.log (q : Real)) = 0 := by
    have hexp : ∑ d' ∈ m'.divisors,
        (-(moebius d' : Real)) * (Real.log (d' : Real) + Real.log (q : Real)) =
        -(∑ d' ∈ m'.divisors, (moebius d' : Real) * Real.log (d' : Real)) -
        Real.log (q : Real) * (∑ d' ∈ m'.divisors, (moebius d' : Real)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d' _; ring
    rw [hexp, hvon, hmu_zero]; ring
  rw [← hdiv_ins, Finset.sum_insert hnot_mem] at hfull
  have hm'R0 : (m' : Real) ≠ 0 := Nat.cast_ne_zero.mpr hm'0.ne'
  have hqR0 : (q : Real) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [Nat.cast_mul, Real.log_mul hm'R0 hqR0]
  linarith

/-- Divisors of a product of three strictly ordered primes `q1 < q2 < q3`. -/
lemma divisors_of_three_primes_ordered {q1 q2 q3 : Nat}
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (h12 : q1 < q2) (h23 : q2 < q3) :
    (q1 * q2 * q3).divisors =
      {1, q1, q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} := by
  have hnz12 : q1 * q2 ≠ 0 := Nat.mul_ne_zero hq1.ne_zero hq2.ne_zero
  have hnz : q1 * q2 * q3 ≠ 0 := Nat.mul_ne_zero hnz12 hq3.ne_zero
  have hnot_q3_12 : ¬ (q3 ∣ q1 * q2) := by
    intro hd
    rcases hq3.prime.dvd_mul.mp hd with h1 | h2
    · have := Nat.le_of_dvd hq1.pos h1; omega
    · have := Nat.le_of_dvd hq2.pos h2; omega
  ext d
  simp only [Nat.mem_divisors, hnz, Ne, not_false_eq_true, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hdvd
    have hdnz : d ≠ 0 := by intro h0; rw [h0] at hdvd; exact hnz (zero_dvd_iff.mp hdvd)
    by_cases hq3d : q3 ∣ d
    · obtain ⟨k, rfl⟩ := hq3d
      have hk_dvd : k ∣ q1 * q2 := by
        obtain ⟨c, hc⟩ := hdvd
        refine ⟨c, ?_⟩
        have : (q1 * q2) * q3 = (k * c) * q3 := by linarith
        exact Nat.eq_of_mul_eq_mul_right hq3.pos this
      have hk_mem : k ∈ ({1, q1, q2, q1 * q2} : Finset Nat) := by
        rw [← divisors_of_prime_mul_prime hq1 hq2 h12, Nat.mem_divisors]
        exact ⟨hk_dvd, hnz12⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
      rcases hk_mem with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring)))))))
    · have hcop : Nat.Coprime d q3 := (hq3.coprime_iff_not_dvd.mpr hq3d).symm
      have hd12 : d ∣ q1 * q2 := hcop.dvd_of_dvd_mul_right hdvd
      have hd_mem : d ∈ ({1, q1, q2, q1 * q2} : Finset Nat) := by
        rw [← divisors_of_prime_mul_prime hq1 hq2 h12, Nat.mem_divisors]
        exact ⟨hd12, hnz12⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) q3
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) q3
    · exact dvd_mul_left _ (q1 * q2)
    · exact dvd_mul_right (q1 * q2) q3
    · refine ⟨q2, by ring⟩
    · refine ⟨q1, by ring⟩
    · exact dvd_refl _

/-- Exact evaluation `muIIUV U V (q1 * q2 * q3) = -2` on the `U`-rough triprime gap band
    `1 ≤ U < q1 < q2 ≤ V < q1 * q2` and `V < q3`. -/
theorem muIIUV_rough_triprime_gap_band {U V q1 q2 q3 : Nat}
    (hU : 1 ≤ U)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hUq1 : U < q1) (h12 : q1 < q2) (hq2V : q2 ≤ V)
    (hV12 : V < q1 * q2) (hVq3 : V < q3) :
    muIIUV U V (q1 * q2 * q3) = -2 := by
  have h23 : q2 < q3 := lt_of_le_of_lt hq2V hVq3
  have h13 : q1 < q3 := lt_trans h12 h23
  have hq1_gt1 : 1 < q1 := hq1.one_lt
  have hq2_gt1 : 1 < q2 := hq2.one_lt
  have hq3_gt1 : 1 < q3 := hq3.one_lt
  have h12_gt_q2 : q2 < q1 * q2 := by nlinarith
  have h13_gt_q3 : q3 < q1 * q3 := by nlinarith
  have h23_gt_q3 : q3 < q2 * q3 := by nlinarith
  have h123_gt : q2 * q3 < q1 * q2 * q3 := by nlinarith
  have h12_ne_q3 : q1 * q2 ≠ q3 := by
    intro heq
    have : q1 ∣ q3 := ⟨q2, heq.symm⟩
    rcases (Nat.dvd_prime hq3).mp this with rfl | rfl <;> omega
  unfold muIIUV
  have hfiltU :
      (q1 * q2 * q3).divisors.filter (fun u => U < u) =
        {q1, q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} := by
    rw [divisors_of_three_primes_ordered hq1 hq2 hq3 h12 h23]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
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
  rw [hfiltU]
  have hm_q1 : q1 ∉ ({q2, q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp; omega
  have hm_q2 : q2 ∉ ({q3, q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp; omega
  have hm_q3 : q3 ∉ ({q1 * q2, q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12_ne_q3.symm, by omega, by omega, by nlinarith⟩
  have hm_12 : q1 * q2 ∉ ({q1 * q3, q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hm_13 : q1 * q3 ∉ ({q2 * q3, q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by nlinarith, by nlinarith⟩
  have hm_23 : q2 * q3 ∉ ({q1 * q2 * q3} : Finset Nat) := by
    simp only [Finset.mem_singleton]; nlinarith
  rw [Finset.sum_insert hm_q1, Finset.sum_insert hm_q2, Finset.sum_insert hm_q3,
      Finset.sum_insert hm_12, Finset.sum_insert hm_13, Finset.sum_insert hm_23,
      Finset.sum_singleton]
  -- Quotients `(q1 * q2 * q3) / u`:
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
  rw [hdiv_q1, hdiv_q2, hdiv_q3, hdiv_12, hdiv_13, hdiv_23, hdiv_123]
  -- Filtered inner divisor sets `(w).divisors.filter (V < ·)`:
  have hf_1 : (1 : Nat).divisors.filter (fun v => V < v) = ∅ := by ext v; simp; omega
  have hf_q1 : q1.divisors.filter (fun v => V < v) = ∅ := by
    rw [hq1.divisors]; ext v; simp; omega
  have hf_q2 : q2.divisors.filter (fun v => V < v) = ∅ := by
    rw [hq2.divisors]; ext v; simp; omega
  have hf_q3 : q3.divisors.filter (fun v => V < v) = {q3} := by
    rw [hq3.divisors]; ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hv⟩
      · omega
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hVq3⟩
  have hf_12 : (q1 * q2).divisors.filter (fun v => V < v) = {q1 * q2} := by
    rw [divisors_of_prime_mul_prime hq1 hq2 h12]
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
      · omega
      · omega
      · omega
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hV12⟩
  have hf_13 : (q1 * q3).divisors.filter (fun v => V < v) = {q3, q1 * q3} := by
    rw [divisors_of_prime_mul_prime hq1 hq3 h13]
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
      · omega
      · omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hVq3⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩
  have hf_23 : (q2 * q3).divisors.filter (fun v => V < v) = {q3, q2 * q3} := by
    rw [divisors_of_prime_mul_prime hq2 hq3 h23]
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hv⟩
      · omega
      · omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hVq3⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩
  rw [hf_23, hf_13, hf_12, hf_q3, hf_q2, hf_q1, hf_1]
  have hne13 : q3 ∉ ({q1 * q3} : Finset Nat) := by simp; omega
  have hne23 : q3 ∉ ({q2 * q3} : Finset Nat) := by simp; omega
  rw [Finset.sum_insert hne23, Finset.sum_insert hne13]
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

/-- Exact Positive Gap-Band Formula on `U`-Rough Triprimes (`Paper 7` Theorem 1.4(vii)):
    Whenever `1 ≤ U < q1 < q2 ≤ V < q1 * q2 ≤ Y < q3` (`q1, q2, q3` prime),
      `K_UV U V Y (q1 * q2 * q3) = log(q1 * q2 * q3) > 0`. -/
theorem K_UV_rough_triprime_gap_band_pos {U V Y q1 q2 q3 : Nat}
    (hU : 1 ≤ U)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hUq1 : U < q1) (h12 : q1 < q2) (hq2V : q2 ≤ V)
    (hV12 : V < q1 * q2) (h12Y : q1 * q2 ≤ Y) (hYq3 : Y < q3) :
    K_UV U V Y (q1 * q2 * q3) = Real.log ((q1 * q2 * q3 : Nat) : Real) ∧
    0 < K_UV U V Y (q1 * q2 * q3) := by
  have hVq3 : V < q3 := lt_trans (lt_of_lt_of_le hV12 h12Y) hYq3
  have hm'1 : 1 < q1 * q2 := by
    have := hq1.one_lt; have := hq2.one_lt; nlinarith
  have hnotpp : ¬ IsPrimePow (q1 * q2) := not_isPrimePow_of_prime_mul_prime hq1 hq2 h12
  have hsup := superYProperSum_of_le_Y hm'1 hnotpp h12Y hq3 hYq3
  have hmu12 : moebius (q1 * q2) = 1 := by
    rw [moebius_mul_prime_of_dvd_lt hq1.pos (dvd_refl q1) hq2 h12,
        ArithmeticFunction.moebius_apply_prime hq1]; ring
  rw [hmu12] at hsup
  have hheq : K_UV U V Y (q1 * q2 * q3) = Real.log ((q1 * q2 * q3 : Nat) : Real) := by
    unfold K_UV
    rw [muIIUV_rough_triprime_gap_band hU hq1 hq2 hq3 hUq1 h12 hq2V hV12 hVq3, hsup]
    push_cast
    ring
  refine ⟨hheq, ?_⟩
  rw [hheq]
  apply Real.log_pos
  have hgt1 : 1 < q1 * q2 * q3 := by
    have := hq3.one_lt; nlinarith
  exact_mod_cast hgt1

/-- Complete 2-Band `U`-Rough Triprime Dichotomy (`Paper 7` Theorem 1.4(vii)):
    For all primes `U < q1 < q2 ≤ V < Y < q3` (`1 ≤ U`) with `q1 * q2 ≤ Y`,
      `K_UV U V Y (q1 * q2 * q3) = if q1 * q2 ≤ V then 0 else log(q1 * q2 * q3)`. -/
theorem K_UV_rough_triprime_dichotomy {U V Y q1 q2 q3 : Nat}
    (hU : 1 ≤ U) (hVY : V < Y)
    (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hq3 : Nat.Prime q3)
    (hUq1 : U < q1) (h12 : q1 < q2) (hq2V : q2 ≤ V)
    (h12Y : q1 * q2 ≤ Y) (hYq3 : Y < q3) :
    K_UV U V Y (q1 * q2 * q3) =
      if q1 * q2 ≤ V then 0 else Real.log ((q1 * q2 * q3 : Nat) : Real) := by
  by_cases hle : q1 * q2 ≤ V
  · rw [if_pos hle]
    have hU12 : U < q1 * q2 := by
      have := hq2.one_lt; nlinarith
    exact K_UV_roughness_free_zero_cone hU hU12
      (not_isPrimePow_of_prime_mul_prime hq1 hq2 h12) hle hVY hq3 hYq3
  · rw [if_neg hle]
    exact (K_UV_rough_triprime_gap_band_pos hU hq1 hq2 hq3 hUq1 h12 hq2V (by omega) h12Y hYq3).1

/-- Sub-Pre-Sieve Decoupling Attenuation Law (`Paper 7` Theorem 1.4(vii)):
    For any decoupling ratio `0 < θU < 1` (`θU = 2 * α_U / δ`) and degree `n ≥ 1`,
    the reverse-sign skew semiprime integral `θU^(2n) / (2n)` is strictly smaller than the
    aligned (`θU = 1`) value `1 / (2n)`, with exact `intervalIntegral` evaluation at `n = 1`. -/
theorem sub_presieve_decoupling_skew_attenuation {θU : Real} {n : Nat}
    (h0 : 0 < θU) (h1 : θU < 1) (hn : 1 ≤ n) :
    θU ^ (2 * n) / (2 * (n : Real)) < (1 : Real) / (2 * (n : Real)) ∧
    (∫ t in (0 : Real)..θU, t) = θU ^ 2 / 2 := by
  have hn_pos : 0 < 2 * n := by omega
  have hpow_lt : θU ^ (2 * n) < 1 := pow_lt_one₀ (le_of_lt h0) h1 (by omega)
  have hden_pos : (0 : Real) < 2 * (n : Real) := by
    have : (0 : Real) < (n : Real) := by exact_mod_cast (by omega : 0 < n)
    linarith
  refine ⟨div_lt_div_of_pos_right hpow_lt hden_pos, ?_⟩
  have hint := intervalIntegral_sub_left_eq_half_sq 0 θU
  simpa only [sub_zero] using hint

/-! ### Part 3: Complete 2D `intervalIntegral` Calculus Bridge for Boundary-Clipped Simplex Cells -/

/-- Pointwise simplex denominator and integrand upper bound on every active cell of `Δ_3(3/20)`:
    whenever `0 < a1 ≤ u1 ≤ b1`, `0 < a2 ≤ u2 ≤ U`, and `u1 + 2 * u2 ≤ 1`, letting
    `V := max a2 (1 - (b1 + U))`, one has `0 < V`, `V ≤ 1 - u1 - u2`, and
    `1 / (u1 * u2 * (1 - u1 - u2)) ≤ 1 / (a1 * a2 * V)`. -/
theorem pointwise_c3_simplex_integrand_le_inv_box
    {a1 b1 a2 U u1 u2 : Real}
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hu1 : a1 ≤ u1 ∧ u1 ≤ b1) (hu2 : a2 ≤ u2 ∧ u2 ≤ U)
    (hsimp : u1 + 2 * u2 ≤ 1) :
    let V := max a2 (1 - (b1 + U))
    0 < V ∧ V ≤ 1 - u1 - u2 ∧
      (1 : Real) / (u1 * u2 * (1 - u1 - u2)) ≤ (1 : Real) / (a1 * a2 * V) := by
  intro V
  have hV_pos : 0 < V := lt_of_lt_of_le ha2 (le_max_left _ _)
  have hV_le : V ≤ 1 - u1 - u2 := by
    dsimp [V]
    apply max_le
    · linarith [hu2.1, hsimp]
    · linarith [hu1.2, hu2.2]
  refine ⟨hV_pos, hV_le, ?_⟩
  have hbox_pos : 0 < a1 * a2 * V := mul_pos (mul_pos ha1 ha2) hV_pos
  have hprod_ge : a1 * a2 * V ≤ u1 * u2 * (1 - u1 - u2) := by
    have h12 : a1 * a2 ≤ u1 * u2 :=
      mul_le_mul hu1.1 hu2.1 (le_of_lt ha2) (le_trans (le_of_lt ha1) hu1.1)
    exact mul_le_mul h12 hV_le (le_of_lt hV_pos)
      (mul_nonneg (le_trans (le_of_lt ha1) hu1.1) (le_trans (le_of_lt ha2) hu2.1))
  exact one_div_le_one_div_of_le hbox_pos hprod_ge

/-- Exact 2D Iterated `intervalIntegral` Upper Bound on Diagonal Simplex Triangles (`i = j` branch
    of `c3CellRatEta320`): integrating any function bounded by `1 / (a * a * V)` over
    `{a ≤ u1 ≤ u2 ≤ U}` is bounded by `(U - a)^2 / (2 * a * a * V)`. -/
theorem intervalIntegral_2d_diagonal_triangle_le
    {a U V : Real} (f : Real → Real → Real)
    (haU : a ≤ U)
    (hIntInner : ∀ u1 ∈ Set.Icc a U, IntervalIntegrable (f u1) MeasureTheory.volume u1 U)
    (hIntOuter : IntervalIntegrable
      (fun u1 => ∫ u2 in u1..U, f u1 u2) MeasureTheory.volume a U)
    (hbound : ∀ u1 ∈ Set.Icc a U, ∀ u2 ∈ Set.Icc u1 U,
      f u1 u2 ≤ (1 : Real) / (a * a * V)) :
    (∫ u1 in a..U, (∫ u2 in u1..U, f u1 u2)) ≤
      (U - a) ^ 2 / (2 * a * a * V) := by
  let C : Real := (1 : Real) / (a * a * V)
  have hInner_le : ∀ u1 ∈ Set.Icc a U, (∫ u2 in u1..U, f u1 u2) ≤ C * (U - u1) := by
    intro u1 hu1
    have hconst_int : IntervalIntegrable (fun _ : Real => C) MeasureTheory.volume u1 U :=
      continuous_const.intervalIntegrable u1 U
    have hm := intervalIntegral.integral_mono_on hu1.2 (hIntInner u1 hu1) hconst_int
      (fun u2 hu2 => hbound u1 hu1 u2 hu2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hOuter_rhs_int : IntervalIntegrable (fun u1 : Real => C * (U - u1)) MeasureTheory.volume a U :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a U
  have hOuter := intervalIntegral.integral_mono_on haU hIntOuter hOuter_rhs_int hInner_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_right_eq_half_sq] at hOuter
  have halg : C * ((U - a) ^ 2 / 2) = (U - a) ^ 2 / (2 * a * a * V) := by
    dsimp [C]
    have h1 : 2 * a * a * V = 2 * (a * a * V) := by ring
    rw [h1, ← div_div]
    ring
  linarith

/-- Exact 2D Iterated `intervalIntegral` Upper Bound on Top-Wall Midpoint-Concave Trapezoid Cells
    (`i < j`, `B1 + 2 * J ≤ D3` branch of `c3CellRatEta320`):
    when `b1 + 2 * a2 ≤ 1`, `u2` runs over `[a2, min b2 ((1 - u1) / 2)]` for every `u1 ∈ [a1, b1]`,
    and the 2D integral of any function bounded by `1 / (a1 * a2 * V)` is bounded by
    `((b1 - a1) / (a1 * a2 * V)) * min (b2 - a2) ((1 - (a1 + b1) / 2) / 2 - a2)`. -/
theorem intervalIntegral_2d_top_wall_midpoint_trapezoid_le
    {a1 b1 a2 b2 V : Real} (f : Real → Real → Real)
    (ha1 : 0 < a1) (hab1 : a1 ≤ b1) (ha2 : 0 < a2) (hab2 : a2 ≤ b2)
    (hmid : b1 + 2 * a2 ≤ 1) (hV : 0 < V)
    (hIntInner : ∀ u1 ∈ Set.Icc a1 b1,
      IntervalIntegrable (f u1) MeasureTheory.volume a2 (min b2 ((1 - u1) / 2)))
    (hIntOuter : IntervalIntegrable
      (fun u1 => ∫ u2 in a2..(min b2 ((1 - u1) / 2)), f u1 u2) MeasureTheory.volume a1 b1)
    (hbound : ∀ u1 ∈ Set.Icc a1 b1, ∀ u2 ∈ Set.Icc a2 (min b2 ((1 - u1) / 2)),
      f u1 u2 ≤ (1 : Real) / (a1 * a2 * V)) :
    (∫ u1 in a1..b1, (∫ u2 in a2..(min b2 ((1 - u1) / 2)), f u1 u2)) ≤
      ((b1 - a1) / (a1 * a2 * V)) * min (b2 - a2) ((1 - (a1 + b1) / 2) / 2 - a2) := by
  let C : Real := (1 : Real) / (a1 * a2 * V)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hInner_le : ∀ u1 ∈ Set.Icc a1 b1,
      (∫ u2 in a2..(min b2 ((1 - u1) / 2)), f u1 u2) ≤
        C * (min b2 ((1 - u1) / 2) - a2) := by
    intro u1 hu1
    have hhi_ge : a2 ≤ min b2 ((1 - u1) / 2) :=
      le_min hab2 (by linarith [hu1.2, hmid])
    have hconst_int : IntervalIntegrable (fun _ : Real => C)
        MeasureTheory.volume a2 (min b2 ((1 - u1) / 2)) :=
      continuous_const.intervalIntegrable a2 _
    have hm := intervalIntegral.integral_mono_on hhi_ge (hIntInner u1 hu1) hconst_int
      (fun u2 hu2 => hbound u1 hu1 u2 hu2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  -- Bound 1: `min b2 ((1 - u1)/2) - a2 ≤ b2 - a2`
  have hbnd1 :
      (∫ u1 in a1..b1, (∫ u2 in a2..(min b2 ((1 - u1) / 2)), f u1 u2)) ≤
        ((b1 - a1) / (a1 * a2 * V)) * (b2 - a2) := by
    have h1 : ∀ u1 ∈ Set.Icc a1 b1,
        (∫ u2 in a2..(min b2 ((1 - u1) / 2)), f u1 u2) ≤ C * (b2 - a2) := by
      intro u1 hu1
      have hmin_le : min b2 ((1 - u1) / 2) - a2 ≤ b2 - a2 :=
        sub_le_sub_right (min_le_left _ _) a2
      exact le_trans (hInner_le u1 hu1) (mul_le_mul_of_nonneg_left hmin_le hC_nn)
    have hrhs_int : IntervalIntegrable (fun _ : Real => C * (b2 - a2)) MeasureTheory.volume a1 b1 :=
      continuous_const.intervalIntegrable a1 b1
    have ho := intervalIntegral.integral_mono_on hab1 hIntOuter hrhs_int h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at ho
    have halg : (b1 - a1) * (C * (b2 - a2)) = ((b1 - a1) / (a1 * a2 * V)) * (b2 - a2) := by
      dsimp [C]; ring
    linarith
  -- Bound 2: `min b2 ((1 - u1)/2) - a2 ≤ (1 - u1)/2 - a2`
  have hbnd2 :
      (∫ u1 in a1..b1, (∫ u2 in a2..(min b2 ((1 - u1) / 2)), f u1 u2)) ≤
        ((b1 - a1) / (a1 * a2 * V)) * ((1 - (a1 + b1) / 2) / 2 - a2) := by
    let g : Real → Real := fun u1 => C * ((1 - b1 - 2 * a2) / 2) + (C / 2) * (b1 - u1)
    have h2 : ∀ u1 ∈ Set.Icc a1 b1,
        (∫ u2 in a2..(min b2 ((1 - u1) / 2)), f u1 u2) ≤ g u1 := by
      intro u1 hu1
      have hmin_le : min b2 ((1 - u1) / 2) - a2 ≤ (1 - u1) / 2 - a2 :=
        sub_le_sub_right (min_le_right _ _) a2
      have hge := le_trans (hInner_le u1 hu1) (mul_le_mul_of_nonneg_left hmin_le hC_nn)
      have hgeq : C * ((1 - u1) / 2 - a2) = g u1 := by dsimp [g]; ring
      linarith
    have hg1 : IntervalIntegrable (fun _ : Real => C * ((1 - b1 - 2 * a2) / 2))
        MeasureTheory.volume a1 b1 :=
      continuous_const.intervalIntegrable a1 b1
    have hg2 : IntervalIntegrable (fun u1 : Real => (C / 2) * (b1 - u1))
        MeasureTheory.volume a1 b1 :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a1 b1
    have ho := intervalIntegral.integral_mono_on hab1 hIntOuter (hg1.add hg2) h2
    rw [intervalIntegral.integral_add hg1 hg2,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral_sub_right_eq_half_sq] at ho
    have halg :
        (b1 - a1) * (C * ((1 - b1 - 2 * a2) / 2)) + (C / 2) * ((b1 - a1) ^ 2 / 2) =
          ((b1 - a1) / (a1 * a2 * V)) * ((1 - (a1 + b1) / 2) / 2 - a2) := by
      dsimp [C]; ring
    linarith
  have hfac_nn : 0 ≤ (b1 - a1) / (a1 * a2 * V) :=
    div_nonneg (sub_nonneg.mpr hab1) (le_of_lt (mul_pos (mul_pos ha1 ha2) hV))
  rw [mul_min_of_nonneg _ _ hfac_nn]
  exact le_min hbnd1 hbnd2

/-- Exact 2D Iterated `intervalIntegral` Upper Bound on Corner-Clipped Top-Wall Cells
    (`B1 + 2 * J > D3` branch of `c3CellRatEta320`):
    with `U = min b2 ((1 - a1) / 2)` (`a2 ≤ U`), for every `u1 ∈ [a1, b1]`, the clamped upper
    endpoint `hi(u1) := max a2 (min b2 ((1 - u1) / 2))` satisfies `a2 ≤ hi(u1) ≤ U`, yielding
    2D integral `≤ ((b1 - a1) * (U - a2)) / (a1 * a2 * V)`. -/
theorem intervalIntegral_2d_top_wall_clipped_box_le
    {a1 b1 a2 b2 V : Real} (f : Real → Real → Real)
    (ha1 : 0 < a1) (hab1 : a1 ≤ b1) (ha2 : 0 < a2) (hV : 0 < V)
    (hUa2 : a2 ≤ min b2 ((1 - a1) / 2))
    (hIntInner : ∀ u1 ∈ Set.Icc a1 b1,
      IntervalIntegrable (f u1) MeasureTheory.volume a2 (max a2 (min b2 ((1 - u1) / 2))))
    (hIntOuter : IntervalIntegrable
      (fun u1 => ∫ u2 in a2..(max a2 (min b2 ((1 - u1) / 2))), f u1 u2) MeasureTheory.volume a1 b1)
    (hbound : ∀ u1 ∈ Set.Icc a1 b1, ∀ u2 ∈ Set.Icc a2 (max a2 (min b2 ((1 - u1) / 2))),
      f u1 u2 ≤ (1 : Real) / (a1 * a2 * V)) :
    let U := min b2 ((1 - a1) / 2)
    (∫ u1 in a1..b1, (∫ u2 in a2..(max a2 (min b2 ((1 - u1) / 2))), f u1 u2)) ≤
      ((b1 - a1) * (U - a2)) / (a1 * a2 * V) := by
  intro U
  let C : Real := (1 : Real) / (a1 * a2 * V)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hInner_le : ∀ u1 ∈ Set.Icc a1 b1,
      (∫ u2 in a2..(max a2 (min b2 ((1 - u1) / 2))), f u1 u2) ≤ C * (U - a2) := by
    intro u1 hu1
    let hi := max a2 (min b2 ((1 - u1) / 2))
    have ha2_hi : a2 ≤ hi := le_max_left _ _
    have hhi_U : hi ≤ U := by
      dsimp [hi, U]
      apply max_le hUa2
      exact min_le_min_left b2 (by linarith [hu1.1])
    have hconst_int : IntervalIntegrable (fun _ : Real => C) MeasureTheory.volume a2 hi :=
      continuous_const.intervalIntegrable a2 hi
    have hm := intervalIntegral.integral_mono_on ha2_hi (hIntInner u1 hu1) hconst_int
      (fun u2 hu2 => hbound u1 hu1 u2 hu2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen : hi - a2 ≤ U - a2 := sub_le_sub_right hhi_U a2
    exact le_trans (by linarith : (∫ u2 in a2..hi, f u1 u2) ≤ C * (hi - a2))
      (mul_le_mul_of_nonneg_left hlen hC_nn)
  have hrhs_int : IntervalIntegrable (fun _ : Real => C * (U - a2)) MeasureTheory.volume a1 b1 :=
    continuous_const.intervalIntegrable a1 b1
  have ho := intervalIntegral.integral_mono_on hab1 hIntOuter hrhs_int hInner_le
  rw [intervalIntegral.integral_const, smul_eq_mul] at ho
  have halg : (b1 - a1) * (C * (U - a2)) = ((b1 - a1) * (U - a2)) / (a1 * a2 * V) := by
    dsimp [C]; ring
  linarith

end GoldbachZfcReduction
