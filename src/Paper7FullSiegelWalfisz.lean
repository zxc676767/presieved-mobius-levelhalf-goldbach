import OddProgressions
import Paper7FromSW

/- Paper 7 Tail Clearance, Module 1 (`Paper7FullSiegelWalfisz.lean`):
   1. Removes the unused `Odd q ∧ Squarefree q` hypotheses from `Paper7Siegel.Target`,
      proving Siegel's Theorem (`full_siegel_lower`) for ALL primitive real Dirichlet
      characters `χ mod q` (`2 ≤ q`, even or odd), and deducing the full unconditional
      Siegel-Walfisz theorem `unconditional_siegel_walfisz : BVSmall.SiegelWalfisz` and
      the full unconditional Bombieri-Vinogradov theorem (`unconditional_full_bv`) in ZFC.
   2. Adapts the `1 + z` Perron rectangle contour shift (`TwistRectangle`) to the twisted
      Moebius series `muTwist χ n = χ n * (moebius n : ℂ)` (`L(muTwist χ, s) * L(χ, s) = 1`),
      establishing `primitive_mobius_siegel_walfisz` across all primitive characters
      (including `r = 1` via `MertensBootstrap.all PsiFromMobius.quantitative`).
   3. Proves the exact `q`-smooth Dirichlet convolution lifting identity and `p^2` Euler-product
      bound `∏_{p | q} (1 - 1/√p)⁻¹ ≤ q^2`, deducing `all_char_mobius_siegel_walfisz` uniformly
      for EVERY modulus `1 ≤ q ≤ (log N)^c` and EVERY `χ : DirichletCharacter ℂ q` in ZFC. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace GoldbachZfcReduction.Paper7FullSiegelWalfisz
noncomputable section
open Finset Filter Complex MeasureTheory intervalIntegral DirichletCharacter ArithmeticFunction
open TwistCoeffs TwistTail TwistModel TwistSharp TwistStrip TwistContour TwistScale TwistThreshold
open PerronBox PerronWindow PerronSeries SiegelSign SiegelAbel SiegelProducts SiegelCost
open BVCharacter BVConductor BVSmall UniformTransfer SquareScales
open scoped Classical ComplexOrder Topology

/- ### 1. Full Unconditional Siegel's Theorem & Bombieri-Vinogradov (Even + Odd Moduli) -/

def FullTarget {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  2 ≤ q ∧ IsPrimitive χ ∧ χ ^ 2 = 1

theorem full_ne_one {q : ℕ} {χ : DirichletCharacter ℂ q} (hc : FullTarget χ) : χ ≠ 1 := by
  intro he
  obtain ⟨hq, hp, _⟩ := hc
  rw [isPrimitive_def, he, conductor_one (by omega : q ≠ 0)] at hp
  omega

theorem full_mix_apply {q r : ℕ} (χ : DirichletCharacter ℂ q) {ψ : DirichletCharacter ℂ r}
    (hp : FullTarget ψ) : bare (SiegelAbel.mix χ ψ) = bare ψ * bare χ := by
  funext n
  have he : starRingEnd ℂ (ψ n) = ψ n := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hp.2.2 n with h | h | h <;> simp [h]
  rw [bare, SiegelAbel.mix, ← OddPeriods.lift_product, he, Pi.mul_apply, mul_comm]
  rfl

theorem full_mix_ne {q r : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hc : FullTarget χ) (hp : FullTarget ψ) (hn : q ≠ r) : SiegelAbel.mix χ ψ ≠ 1 := by
  intro he
  letI : NeZero q := ⟨by have := hc.1; omega⟩
  letI : NeZero r := ⟨by have := hp.1; omega⟩
  have h := mul_inv_eq_one.mp he
  have ha := dvd_mul_right q r
  have hb := dvd_mul_left r q
  exact hn (Nat.dvd_antisymm (ConductorExact.minimal ha hb hc.2.1 h)
    (ConductorExact.minimal hb ha hp.2.1 h.symm))

theorem full_good {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hc : FullTarget χ) :
    Positive (single χ) χ.zetaMul := by
  refine ⟨(differentiable_LFunctionTrivChar₁ 1).mul
    (differentiable_LFunction (full_ne_one hc)), DirichletCharacter.zetaMul_nonneg hc.2.2,
    χ.isMultiplicative_zetaMul.1, fun s hs => χ.LSeriesSummable_zetaMul hs, ?_⟩
  intro s hs
  rw [single, Z_right hs, LFunction_eq_LSeries χ hs, ← SiegelPair.zconv,
    LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) (bare_sum χ hs),
    LSeries_one_eq_riemannZeta hs, mul_assoc]
  rfl

theorem full_good_pair {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hc : FullTarget χ) (hp : FullTarget ψ) (hn : q ≠ r) :
    Positive (doubleL χ ψ) (SiegelPair.pair χ ψ) := by
  refine ⟨(full_good hc).entire.mul ((differentiable_LFunction (full_ne_one hp)).mul
    (differentiable_LFunction (full_mix_ne hc hp hn))),
    SiegelPair.nonneg χ ψ hc.2.2 hp.2.2, (SiegelPair.mult χ ψ).1,
    fun s hs => SiegelPair.summable χ ψ hs, ?_⟩
  intro s hs
  rw [doubleL, single, Z_right hs, LFunction_eq_LSeries χ hs,
    LFunction_eq_LSeries ψ hs, LFunction_eq_LSeries (SiegelAbel.mix χ ψ) hs,
    SiegelPair.product χ ψ hs, ← full_mix_apply χ hp]
  simp only [mul_assoc]
  rfl

theorem full_growth_single :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, FullTarget χ →
      ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖dslope (single χ) 1 z‖ ≤ C * (q : ℝ) ^ 2 := by
  obtain ⟨C, hc, hC⟩ := bound_Z
  have h0 : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  have hc0 : 0 < C := by linarith
  refine ⟨max 1 (4 * C * (4 * ZeroAbel.K)), le_max_left _ _, ?_⟩
  intro q _ χ hχ z hz
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hd : ∀ w : ℂ, ‖w - 2‖ ≤ 3 / 2 → ‖single χ w‖ ≤ C * (4 * ZeroAbel.K * q) := by
    intro w hw
    rw [single, norm_mul]
    exact mul_le_mul (hC w hw) (coarse χ (full_ne_one hχ) hw) (norm_nonneg _) hc0.le
  refine (slope_bound hd z hz).trans ?_
  rw [show 4 * (C * (4 * ZeroAbel.K * q)) = 4 * C * (4 * ZeroAbel.K) * q by ring]
  exact mul_le_mul (le_max_right _ _) (le_self_pow₀ hq (by decide)) (by positivity) (by positivity)

theorem full_growth_pair {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hc : FullTarget χ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ, ∀ [NeZero r], ∀ ψ : DirichletCharacter ℂ r, FullTarget ψ → q ≠ r →
      ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖dslope (doubleL χ ψ) 1 z‖ ≤ C * (r : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    (full_good hc).entire.continuous.continuousOn
  have h0 : 0 ≤ ZeroAbel.K := tsum_nonneg ZeroAbel.p_nonneg
  have hc0 : 0 ≤ C := (norm_nonneg _).trans (hC 2 (Metric.mem_closedBall_self (by norm_num)))
  let B := 4 * C * (4 * ZeroAbel.K) ^ 2 * q
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro r _ ψ hp hn z hz
  have hd : ∀ w : ℂ, ‖w - 2‖ ≤ 3 / 2 → ‖doubleL χ ψ w‖ ≤
      C * ((4 * ZeroAbel.K * r) * (4 * ZeroAbel.K * (↑(q * r : ℕ) : ℝ))) := by
    intro w hw
    rw [doubleL, norm_mul, norm_mul]
    exact mul_le_mul (hC w (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw))
      (mul_le_mul (coarse ψ (full_ne_one hp) hw) (coarse _ (full_mix_ne hc hp hn) hw)
        (norm_nonneg _) (by positivity)) (by positivity) hc0
  refine (slope_bound hd z hz).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg (r : ℝ)))
  rw [Nat.cast_mul]; unfold B; exact le_of_eq (by ring)

theorem full_cross {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hc : FullTarget χ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, ∀ [NeZero r], ∀ ψ : DirichletCharacter ℂ r,
      FullTarget ψ → q ≠ r → ‖doubleL χ ψ 1‖ ≤ B * (r : ℝ) ^ (ε / 2) * ‖LFunction ψ 1‖ := by
  have h1 := Real.log_natCast_nonneg q
  have h2 : 0 < ε / 2 := by positivity
  refine ⟨‖LFunction χ 1‖ * (25 + 3 * Real.log q + 3 / (ε / 2)), by positivity, ?_⟩
  intro r _ ψ hp hn
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hx : ‖LFunction (SiegelAbel.mix χ ψ) 1‖ ≤
      (25 + 3 * Real.log q + 3 / (ε / 2)) * (r : ℝ) ^ (ε / 2) := by
    refine (at_one _ (full_mix_ne hc hp hn)).trans ?_
    rw [Nat.cast_mul, Real.log_mul hq.ne' hr.ne']
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 25 + 3 * Real.log q)
      (Real.one_le_rpow hr1 h2.le)
    have h4 := Real.log_le_rpow_div hr.le h2
    rw [div_eq_mul_inv] at h4; rw [div_eq_mul_inv]
    linarith only [h3, h4]
  rw [doubleL, SiegelProducts.one, norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

theorem full_fixed (q : ℕ) [NeZero q] (ε : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ χ : DirichletCharacter ℂ q,
      FullTarget χ → D / (q : ℝ) ^ ε ≤ ‖LFunction χ 1‖ := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hh : ∀ᶠ D : ℝ in 𝓝[>] 0, ∀ χ : DirichletCharacter ℂ q,
      FullTarget χ → D / (q : ℝ) ^ ε ≤ ‖LFunction χ 1‖ := by
    refine eventually_all.mpr fun χ => ?_
    by_cases hχ : FullTarget χ
    · have hn := norm_pos_iff.mpr (LFunction_apply_one_ne_zero (full_ne_one hχ))
      have hp : 0 < ‖LFunction χ 1‖ * (q : ℝ) ^ ε := by positivity
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with D hD
      exact fun _ => (div_le_iff₀ (by positivity)).mpr (le_of_lt hD)
    · exact Eventually.of_forall fun _ h => (hχ h).elim
  obtain ⟨D, hD, hD'⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨D, hD', hD⟩

theorem full_find_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {d : ℝ}
    (hc : FullTarget χ) (hd : 0 < d) (hs : (single χ ((1 - d : ℝ) : ℂ)).re < 0) :
    ∃ u : ℝ, 0 < u ∧ u ≤ d ∧ single χ ((1 - u : ℝ) : ℂ) = 0 := by
  let f := fun x : ℝ => (single χ ((1 - x : ℝ) : ℂ)).re
  have h := full_good hc
  have h1 : 0 ≤ (single χ 1).re := (Complex.nonneg_iff.mp (residue h)).1
  have h0 : 0 ≤ f 0 := by simpa [f] using h1
  have hf : Continuous f :=
    Complex.continuous_re.comp (h.entire.continuous.comp
      (by fun_prop : Continuous (fun x : ℝ => ((1 - x : ℝ) : ℂ))))
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hd.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f d) (f 0) from ⟨hs.le, h0⟩)
  have hz : single χ ((1 - u : ℝ) : ℂ) = 0 := Complex.ext he (real_axis h (1 - u))
  refine ⟨u, hu.1.lt_of_ne ?_, hu.2, hz⟩
  intro he'
  apply LFunction_apply_one_ne_zero (full_ne_one hc)
  simpa only [← he', sub_zero, Complex.ofReal_one, SiegelProducts.one] using hz

theorem full_with_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ε d : ℝ} {k : ℕ}
    (hc : FullTarget χ) (he : 0 < ε) (hk : k ≠ 0) (hs : 2 ≤ ε / 2 * k)
    (hd : 0 < d) (hw : (1 + 2 * d) ^ (k + 1) ≤ 3 / 2)
    (hz : single χ ((1 - d : ℝ) : ℂ) = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, ∀ [NeZero r], ∀ ψ : DirichletCharacter ℂ r,
      FullTarget ψ → D / (r : ℝ) ^ ε ≤ ‖LFunction ψ 1‖ := by
  obtain ⟨B, hb, hB⟩ := full_cross hc he
  obtain ⟨C, hc', hC⟩ := full_growth_pair hc
  obtain ⟨D, hD, h⟩ := force hs hk hd hw hb hc'
  obtain ⟨E, hE, hfixed⟩ := full_fixed q ε
  refine ⟨min D E, lt_min hD hE, ?_⟩
  intro r _ ψ hp
  rcases eq_or_ne q r with hq | hq
  · subst r
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hfixed ψ hp)
  · refine (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    by_contra h_not
    have hbad := lt_of_not_ge h_not
    have hu := h r _ (by exact_mod_cast NeZero.pos r) hbad _ _ (full_good_pair hc hp hq)
      (hB r ψ hp hq) (hC r ψ hp hq)
    rw [doubleL, hz, zero_mul, Complex.zero_re] at hu
    exact lt_irrefl _ hu

/-- Unconditional Siegel's theorem in ZFC for ALL primitive real Dirichlet characters
    (both odd and even moduli `q ≥ 2`). -/
theorem full_siegel_lower :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, ∀ [NeZero q],
      ∀ χ : DirichletCharacter ℂ q, FullTarget χ → D / (q : ℝ) ^ ε ≤ ‖LFunction χ 1‖ := by
  intro ε he
  obtain ⟨k, hk, hs, d, hd, hw⟩ := pick he
  obtain ⟨C, hc, hC⟩ := full_growth_single
  obtain ⟨D, hD, h⟩ := force hs hk hd hw (show (0 : ℝ) ≤ 1 by norm_num) hc
  by_contra bad
  apply bad
  refine ⟨D, hD, ?_⟩
  intro q _ χ hp
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  by_contra h_not
  have hbad := lt_of_not_ge h_not
  have hu := h q _ hq hbad _ _ (full_good hp) (by
    rw [SiegelProducts.one, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hq (by positivity))) (hC q χ hp)
  obtain ⟨u, hu0, hu', hz⟩ := full_find_zero hp hd hu
  have hw' : (1 + 2 * u) ^ (k + 1) ≤ 3 / 2 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) (k + 1)).trans hw
  exact bad (full_with_zero hp he hk hs hu0 hw' hz)

/-- Unconditional Siegel-Walfisz theorem in ZFC across ALL moduli `r ≥ 1` (even and odd). -/
theorem unconditional_siegel_walfisz : BVSmall.SiegelWalfisz := by
  intro b c hb hc
  have he : 0 < 1 / (88 * c) := by positivity
  have hs : c * (1 / (88 * c)) < 1 / 44 := by
    rw [show c * (1 / (88 * c)) = 1 / 88 by field_simp; ring]; norm_num
  obtain ⟨D, hD, hS⟩ := full_siegel_lower _ he
  obtain ⟨C₁, hC₁, h₁⟩ := PsiFromMobius.quantitative b hb
  let H := max C₁ 2988
  have hH : 0 ≤ H := le_trans hC₁ (le_max_left _ _)
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨H, hH, ?_⟩
  filter_upwards [h₁, TwistThreshold.ordinary (b := b) (c := c) hb hc,
    TwistDecay.nonreal (b := b) (c := c) hb hc,
    hu.eventually (Paper7Siegel.compare he hD hs), absorb b]
    with t ht₁ hord hnr hcmp h0
  have hs_nn : 0 ≤ scale t b := by
    have : 0 < Real.log t := by linarith [h0.2.1]
    unfold UniformTransfer.scale; positivity
  intro r hr hrc χ hχ
  rcases eq_or_lt_of_le (show 1 ≤ r from hr) with rfl | hr2
  · rw [OddProgressions.err_mod_one_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn)
  · letI : NeZero r := ⟨by omega⟩
    have hne : χ ≠ 1 := by
      rintro rfl
      have hcond := (isPrimitive_def (1 : DirichletCharacter ℂ r)).mp hχ
      rw [conductor_one (by omega : r ≠ 0)] at hcond
      omega
    rw [BVCharacter.err, if_neg hne, sub_zero]
    by_cases hsq : χ ^ 2 = 1
    · have hL : 1 / TwistThreshold.root (Real.log t) ≤ ‖LFunction χ 1‖ :=
        (hcmp r hr hrc).trans (hS r χ ⟨hr2, hχ, hsq⟩)
      exact (hord r hrc χ hne hL).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)
    · exact (hnr r hr hrc χ hsq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)

/-- Full unconditional Bombieri-Vinogradov theorem across ALL moduli `1 ≤ q ≤ Q` in ZFC. -/
theorem unconditional_full_bv {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (b + 8) →
      (∑ q ∈ Icc 1 Q, family X q) ≤ B * scale X b :=
  Paper7FromSW.uniform_bv unconditional_siegel_walfisz hb

/- ### 2. Twisted Moebius Perron Rectangle Shift (`muTwist χ`) -/

def muTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ n * (moebius n : ℂ)

def muPref {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, muTwist χ n

theorem muTwist_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖muTwist χ n‖ ≤ 1 := by
  rw [muTwist, norm_mul, Complex.norm_intCast]
  exact mul_le_one₀ (χ.norm_le_one _) (by exact_mod_cast abs_nonneg (moebius n))
    (by exact_mod_cast abs_moebius_le_one)

theorem muTwist_sum {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (muTwist χ) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (f := muTwist χ) (m := 1) ?_ hs
  intro n _
  exact muTwist_norm_le χ n

theorem muTwist_conv_bare {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.convolution (muTwist χ) (bare χ) = (fun n => if n = 1 then (1 : ℂ) else 0) := by
  funext n
  rw [LSeries.convolution_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.divisorsAntidiagonal_zero]
  · have hterm : ∀ p ∈ n.divisorsAntidiagonal,
        muTwist χ p.1 * bare χ p.2 = χ n * (moebius p.1 : ℂ) := by
      intro p hp
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
      unfold muTwist bare
      rw [← hmul, Nat.cast_mul, map_mul]
      ring
    dsimp only
    rw [sum_congr rfl hterm, ← mul_sum]
    have hmu : (∑ p ∈ n.divisorsAntidiagonal, (moebius p.1 : ℂ)) =
        ((∑ d ∈ n.divisors, moebius d : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      exact Nat.sum_divisorsAntidiagonal fun d _ => (moebius d : ℂ)
    rw [hmu, GoldbachZfcReduction.sum_moebius_divisors]
    by_cases hn1 : n = 1
    · subst hn1; simp
    · simp [hn1]

theorem muTwist_LSeries_mul_bare {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (muTwist χ) s * LSeries (bare χ) s = 1 := by
  rw [← LSeries_convolution' (muTwist_sum χ hs) (bare_sum χ hs), muTwist_conv_bare]
  rw [LSeries]
  have h1 : ∀ n : ℕ, LSeries.term (fun k => if k = 1 then (1 : ℂ) else 0) s n =
      if n = 1 then (1 : ℂ) else 0 := by
    intro n
    by_cases hn1 : n = 1
    · subst hn1; simp [LSeries.term]
    · simp [LSeries.term, hn1]
  simp_rw [h1]
  exact tsum_ite_eq 1 (1 : ℂ)

def muSignal {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z * y) / (1 + z) * LSeries (muTwist χ) (1 + z)

def muPiece {q : ℕ} (χ : DirichletCharacter ℂ q) (N M : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 M, muTwist χ n / N * PerronBox.ker (gap N n) (1 + z)

def muRatio {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) (z : ℂ) : ℂ :=
  1 / poly (bare χ) (1 + z) m

def muProxy {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) (y : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z * y) / (1 + z) * muRatio χ m z

theorem mu_split_term {q N n : ℕ} (χ : DirichletCharacter ℂ q)
    (hn : 1 ≤ n) (hN : 1 ≤ N) (z : ℂ) :
    muTwist χ n / N * PerronBox.ker (gap N n) (1 + z) =
      Complex.exp (z * Real.log N) / (1 + z) * (muTwist χ n * (n : ℂ) ^ (-(1 + z))) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [PerronBox.ker, gap, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
    add_mul (1 : ℂ) z (Real.log N), one_mul, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (by exact_mod_cast hN : (0 : ℝ) < N), Complex.ofReal_natCast,
    Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn0,
    Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast, mul_comm (1 + z) (Complex.log n)]
  conv_rhs =>
    rw [← one_mul (Complex.exp _ / _ * _)]
    lhs
    rw [← inv_mul_cancel₀ hN0]
  ring

theorem mu_term_bound {q N n : ℕ} (χ : DirichletCharacter ℂ q)
    (hN : 1 ≤ N) (hn : 1 ≤ n) {u : ℝ} (hy : u * Real.log N = 1) :
    ‖muTwist χ n / N‖ * Real.exp ((1 + u) * gap N n) ≤ 3 * PerronSeries.weight u n := by
  rw [norm_div, Complex.norm_natCast,
    show ‖muTwist χ n‖ / (N : ℝ) = ‖muTwist χ n‖ * (1 / (N : ℝ)) by ring,
    mul_assoc, TwistMass.exp_gap hN hn, hy]
  exact (mul_le_mul (muTwist_norm_le χ n) (mul_le_mul_of_nonneg_right
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
    (by unfold PerronSeries.weight; positivity : 0 ≤ PerronSeries.weight u n))
    (by unfold PerronSeries.weight; positivity) zero_le_one).trans_eq (by ring)

theorem mu_l_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (t : ℝ) :
    ‖LSeries (muTwist χ) (1 + pt u t)‖ ≤ 16 / u := by
  have hs : 1 < (1 + pt u t).re := by simp [pt, hu]
  apply le_of_tendsto (TwistTail.series (muTwist_sum χ hs)).norm
  refine Eventually.of_forall fun M => ?_
  unfold TwistTail.poly
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (PerronSeries.total hu hu' M))
  intro n hn
  have hp : 0 < n := (mem_Icc.mp hn).1
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp, show (-(1 + pt u t)).re = -(1 + u) by simp [pt]]
  exact mul_le_of_le_one_left (by positivity) (muTwist_norm_le χ n)

theorem mu_l_cont {q : ℕ} (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 < u) :
    Continuous (fun t : ℝ => LSeries (muTwist χ) (1 + pt u t)) := by
  have hb := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := muTwist χ) (x := 1) (fun _ h => muTwist_sum χ (by simpa using h))
  apply continuous_iff_continuousAt.mpr
  intro t
  have hs := lt_of_le_of_lt hb (EReal.coe_lt_coe_iff.mpr
    (show 1 < (1 + pt u t).re by simp [pt, hu]))
  exact (LSeries_hasDerivAt hs).continuousAt.comp (f := fun t => 1 + pt u t)
    (by unfold pt; fun_prop)

theorem mu_point_limit {q N : ℕ} (χ : DirichletCharacter ℂ q)
    (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    Tendsto (fun M => muPiece χ N M (pt u t)) atTop (nhds (muSignal χ (Real.log N) (pt u t))) := by
  have hs := TwistTail.series (muTwist_sum χ (by simp [pt, hu] : 1 < (1 + pt u t).re))
  refine (hs.const_mul (Complex.exp (pt u t * Real.log N) / (1 + pt u t))).congr'
    (Eventually.of_forall fun M => ?_)
  change Complex.exp (pt u t * Real.log N) / (1 + pt u t) *
    TwistTail.poly (muTwist χ) (1 + pt u t) M = muPiece χ N M (pt u t)
  rw [TwistTail.poly, mul_sum, muPiece]
  exact sum_congr rfl fun n hn => (mu_split_term χ (mem_Icc.mp hn).1 hN _).symm

theorem mu_dom {q N : ℕ} (χ : DirichletCharacter ℂ q)
    (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hy : u * Real.log N = 1)
    (M : ℕ) (t : ℝ) : ‖muPiece χ N M (pt u t)‖ ≤ 3 * (16 / u) := by
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (PerronSeries.total hu hu' M) (by norm_num : (0 : ℝ) ≤ 3)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [norm_mul, TwistSharp.plus, PerronEdges.modulus]
  have hz : 1 ≤ ‖pt (1 + u) t‖ := by
    have he := Complex.abs_re_le_abs (pt (1 + u) t)
    simpa [pt, abs_of_pos (show 0 < 1 + u by linarith)] using
      (le_trans (by simp [pt, abs_of_pos (show 0 < 1 + u by linarith), hu.le] :
        1 ≤ |(pt (1 + u) t).re|) he)
  exact (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hz)
    (norm_nonneg _)).trans (mu_term_bound χ hN (mem_Icc.mp hn).1 hy)

theorem mu_inversion {q N : ℕ} (χ : DirichletCharacter ℂ q)
    (hN : 1 ≤ N) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hy : u * Real.log N = 1) (T : ℝ) :
    Tendsto (fun M => ∑ n ∈ Icc 1 M, muTwist χ n / N * V (PerronBox.ker (gap N n)) (1 + u) T)
      atTop (nhds (V (muSignal χ (Real.log N)) u T)) := by
  have hp : 0 < 1 + u := by linarith
  have hh : Tendsto (fun M => V (muPiece χ N M) u T)
      atTop (nhds (V (muSignal χ (Real.log N)) u T)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 3 * (16 / u))
    · refine Eventually.of_forall fun M => Continuous.aestronglyMeasurable ?_
      simp only [muPiece, TwistSharp.plus]
      exact continuous_finset_sum _ fun _ _ => continuous_const.mul (cv hp.ne' _)
    · exact Eventually.of_forall fun M => Eventually.of_forall fun t _ => mu_dom χ hN hu hu' hy M t
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ => mu_point_limit χ hN hu t
  refine hh.congr' (Eventually.of_forall fun M => ?_)
  unfold V muPiece
  simp only [TwistSharp.plus]
  rw [intervalIntegral.integral_finset_sum]
  · exact sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  · exact fun n _ => (continuous_const.mul (cv hp.ne' (gap N n))).intervalIntegrable _ _

theorem mu_coefficient {q n N : ℕ} (χ : DirichletCharacter ℂ q) {u T d : ℝ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hu : 0 < u) (ht : 2 * (1 + u) ≤ T)
    (hy : u * Real.log N = 1) (hd : 0 < d) (hs : d ≤ 1 / 2) (hl1 : 1 ≤ Real.log N) :
    ‖muTwist χ n / N * V (PerronBox.ker (gap N n)) (1 + u) T -
      muTwist χ n / N * (if n ≤ N then mass (1 + u) T else 0)‖ ≤
      (if |gap N n| ≤ d then 60 / (N : ℝ) else 0) * Real.log N +
        30 / (T * d) * PerronSeries.weight u n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) < N := by exact_mod_cast hN
  have hg : 0 ≤ gap N n ↔ n ≤ N := by
    rw [gap, sub_nonneg, Real.log_le_log_iff hp hq, Nat.cast_le]
  have h := PerronEdges.kernel (by positivity : 0 < 1 + u) ht (gap N n)
  rw [if_congr hg rfl rfl] at h
  rw [← mul_sub, norm_mul]
  have hT_pos : 0 < T := by linarith
  have hw : 0 ≤ PerronSeries.weight u n := by unfold PerronSeries.weight; positivity
  by_cases hnear : |gap N n| ≤ d
  · rw [if_pos hnear]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h1 := (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ 1 + T * |gap N n|
      by linarith [show 0 ≤ T * |gap N n| by positivity])).trans h
    have h2 : (1 + u) * gap N n ≤ 1 := by nlinarith [(abs_le.mp hnear).2]
    have h3 : 10 * Real.exp ((1 + u) * gap N n) ≤ 30 := by
      linarith [Real.exp_le_exp.mpr h2, Real.exp_one_lt_d9]
    rw [norm_div, Complex.norm_natCast]
    have h4 : ‖muTwist χ n‖ / (N : ℝ) * ‖V (PerronBox.ker (gap N n)) (1 + u) T -
        if n ≤ N then mass (1 + u) T else 0‖ ≤ (1 / (N : ℝ)) * 30 :=
      mul_le_mul (div_le_div_of_nonneg_right (muTwist_norm_le χ n) hq.le)
        (h1.trans h3) (norm_nonneg _) (by positivity)
    have h5 : (1 / (N : ℝ)) * 30 ≤ (60 / (N : ℝ)) * 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      nlinarith [show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity]
    exact (h4.trans h5).trans (mul_le_mul_of_nonneg_left hl1 (by positivity))
  · rw [if_neg hnear, zero_mul, zero_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hb : T * d ≤ 1 + T * |gap N n| := by nlinarith [lt_of_not_ge hnear]
    rw [mul_assoc, mul_comm _ (T * d)]
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hb
      (norm_nonneg _)).trans h) (norm_nonneg _)).trans ?_
    linarith only [mu_term_bound χ hN hn hy]

theorem mu_sharp {q N : ℕ} (χ : DirichletCharacter ℂ q) {u T d : ℝ}
    (hN : 1 ≤ N) (hu : 0 < u) (hu' : u ≤ 1) (ht : 2 * (1 + u) ≤ T)
    (hy : u * Real.log N = 1) (hd : 0 < d) (hs : d ≤ 1 / 2) (hl1 : 1 ≤ Real.log N) :
    ‖muPref χ N‖ / N ≤ ‖V (muSignal χ (Real.log N)) u T‖ +
      ((180 * d + 60 / (N : ℝ)) * Real.log N + 30 / (T * d) * (64 / u ^ 2)) := by
  let z := muPref χ N / (N : ℂ)
  have hcut : ∀ M : ℕ, N ≤ M →
      (∑ n ∈ Icc 1 M, muTwist χ n / N * (if n ≤ N then mass (1 + u) T else 0)) =
        z * mass (1 + u) T := by
    intro M hm
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, ← sum_div]
    have hf : (Icc 1 M).filter (fun n => n ≤ N) = Icc 1 N := by
      ext n; simp only [mem_filter, mem_Icc]; omega
    rw [hf]; rfl
  have h16_64 : 16 / u ≤ 64 / u ^ 2 := by
    rw [div_le_div_iff₀ hu (sq_pos_of_pos hu)]
    nlinarith
  have h : ‖V (muSignal χ (Real.log N)) u T - z * mass (1 + u) T‖ ≤
      (180 * d + 60 / (N : ℝ)) * Real.log N + 30 / (T * d) * (64 / u ^ 2) := by
    apply le_of_tendsto (((mu_inversion χ hN hu hu' hy T).sub_const (z * mass (1 + u) T)).norm)
    filter_upwards [eventually_ge_atTop N] with M hm
    rw [← hcut M hm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun n hn =>
      mu_coefficient χ (mem_Icc.mp hn).1 hN hu ht hy hd hs hl1).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    have hp : 0 < T := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_right (PerronWindow.cost hN hd hs M)
      (Real.log_natCast_nonneg N))
      (mul_le_mul_of_nonneg_left ((PerronSeries.total hu hu' M).trans h16_64) (by positivity))
  have hb := norm_sub_le_norm_sub_add_norm_sub (z * mass (1 + u) T)
    (V (muSignal χ (Real.log N)) u T) 0
  rw [sub_zero, sub_zero, norm_sub_rev, norm_mul] at hb
  have hz : ‖muPref χ N‖ / N = ‖z‖ := by unfold z; rw [norm_div, Complex.norm_natCast]
  rw [hz]
  linarith only [h, hb, le_mul_of_one_le_right (norm_nonneg z)
    (PerronMass.lower (by positivity : 0 < 1 + u) (by linarith : 0 < T))]

theorem mu_ratio_bound {q m : ℕ} {y u T L r x t : ℝ} {χ : DirichletCharacter ℂ q}
    (h : Data χ m y u T L r) (hx : x ∈ Set.Icc (-r) u) (ht : |t| ≤ T) :
    ‖muRatio χ m (pt x t)‖ ≤ 3 * y ^ 2 := by
  have hy1 : 1 ≤ y := y_big h
  have hy0 : 0 < y := by linarith
  rw [muRatio, norm_div, norm_one]
  calc 1 / ‖poly (bare χ) (1 + pt x t) m‖
      ≤ 1 / (1 / y) := one_div_le_one_div_of_le (by positivity) (h.lower t ht x hx)
    _ = y := one_div_one_div y
    _ ≤ 3 * y ^ 2 := by nlinarith

theorem move_muProxy {q m : ℕ} {y u T L r : ℝ} {χ : DirichletCharacter ℂ q}
    (h : Data χ m y u T L r) :
    V (muProxy χ m y) u T = edge (muProxy χ m y) (-r) u T := by
  apply move
  intro z hz
  have hi := mem_reProdIm.mp hz
  rw [Set.uIcc_of_le (by linarith [h.pos, h.span] : -r ≤ u),
    Set.uIcc_of_le (by linarith [high h.param] : -T ≤ T)] at hi
  have he : poly (bare χ) (1 + z) m ≠ 0 := by
    simpa [pt] using nonzero h hi.1 (abs_le.mpr hi.2)
  have hz' : 1 + z ≠ 0 := by
    intro hh
    have ha := congrArg Complex.re hh
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at ha
    linarith [hi.1.1, h.short]
  apply DifferentiableAt.differentiableWithinAt
  unfold muProxy muRatio
  exact DifferentiableAt.mul (DifferentiableAt.div (by fun_prop) (by fun_prop) hz')
    (DifferentiableAt.div (differentiableAt_const (1 : ℂ)) (entire (bare χ) m z) he)

theorem mu_compare {q m : ℕ} [NeZero q] {y u T L r t : ℝ} {χ : DirichletCharacter ℂ q}
    (h : Data χ m y u T L r) (ht : |t| ≤ T) :
    ‖LSeries (muTwist χ) (1 + pt u t) - muRatio χ m (1 * pt u t)‖ ≤ 65 / T ^ 3 := by
  rw [one_mul]
  let s := 1 + pt u t
  let F := LSeries (muTwist χ) s
  let P := poly (bare χ) s m
  have hy := y_big h
  have hT : 1 ≤ T := hy.trans h.top
  have hp : 0 < T := by linarith
  have hu' : u ≤ 1 := by linarith [h.span, h.short]
  have hs : 1 < s.re := by simp [s, pt, h.pos]
  have hx : u ∈ Set.Icc (-r) u := ⟨by linarith [h.pos, h.span], le_rfl⟩
  have hn : P ≠ 0 := nonzero h hx ht
  have he : F - 1 / P = (F * (P - LSeries (bare χ) s)) / P := by
    have hmul := muTwist_LSeries_mul_bare χ hs
    change F * LSeries (bare χ) s = 1 at hmul
    rw [mul_sub, hmul, sub_div, mul_div_cancel_right₀ F hn]
  have ht' : |t| ≤ 2 * T := by linarith
  have ha := small h.param (plain _ h.nontriv) h.level h.pos hu' ht' (bare_sum χ hs)
  have hf : ‖F‖ ≤ 64 * T ^ 2 := by
    refine (mu_l_bound χ h.pos hu' t).trans ?_
    have hu : 1 / u = y := (div_eq_iff h.pos.ne').mpr (by rw [mul_comm, h.scale])
    rw [show 16 / u = 16 * (1 / u) by ring, hu]
    nlinarith [h.top]
  change ‖F - 1 / P‖ ≤ _
  rw [he, norm_div, norm_mul, norm_sub_rev]
  have hd : 1 / T ≤ ‖P‖ := (one_div_le_one_div_of_le (by linarith) h.top).trans (h.lower t ht u hx)
  refine (div_le_div₀ (by positivity : 0 ≤ 64 * T ^ 2 * (1 / T ^ 6))
    (mul_le_mul hf ha (norm_nonneg _) (by positivity)) (by positivity) hd).trans ?_
  rw [show 64 * T ^ 2 * (1 / T ^ 6) / (1 / T) = 64 / T ^ 3 by field_simp; ring]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem mu_contour_bound {q m : ℕ} [NeZero q] {y u T L r : ℝ} {χ : DirichletCharacter ℂ q}
    (h : Data χ m y u T L r) :
    ‖V (muSignal χ y) u T‖ ≤ 828 * y ^ 2 / T := by
  have hp : 1 ≤ T := by linarith [high h.param]
  have hp0 : 0 < T := by linarith
  have hy0 : 0 < y := by linarith [y_big h]
  have hu := h.pos
  have hx : u ∈ Set.Icc (-r) u := ⟨by linarith [h.span], le_rfl⟩
  have hc : Continuous (fun t => pt u t) := by unfold pt; fun_prop
  have hd : Continuous (fun t => Complex.exp (pt u t * y) / (1 + pt u t)) := by
    refine Continuous.div (by unfold pt; fun_prop) (by unfold pt; fun_prop) fun t => ?_
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_plus (by linarith : -(1 / 2) ≤ u) t))
  have hi : Continuous (fun t => muSignal χ y (pt u t)) := hd.mul (mu_l_cont χ hu)
  have hj : ContinuousOn (fun t => muProxy χ m y (pt u t)) (Set.uIcc (-T) T) := by
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)]
    exact hd.continuousOn.mul (ContinuousOn.div continuousOn_const
      (((entire (bare χ) m).continuous.comp hc).continuousOn)
      (fun _ ht => nonzero h hx (abs_le.mpr ht)))
  have hcmp : ‖V (muSignal χ y) u T - V (muProxy χ m y) u T‖ ≤ 780 / T ^ 2 := by
    unfold V
    rw [← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) hj.intervalIntegrable]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 * (65 / T ^ 3)) ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
      intro t ht
      rw [muSignal, muProxy, ← mul_sub, norm_mul, norm_div, Complex.norm_eq_abs, Complex.abs_exp,
        show (pt u t * y).re = 1 by simpa [pt] using h.scale]
      have hmc := mu_compare h (abs_le.mpr ⟨ht.1.le, ht.2⟩)
      rw [one_mul] at hmc
      exact mul_le_mul ((div_le_div₀ (by norm_num : (0 : ℝ) ≤ 3)
        (by linarith [Real.exp_one_lt_d9]) (by norm_num)
        (norm_plus (by linarith : -(1 / 2) ≤ u) t)).trans (by norm_num))
        hmc (norm_nonneg _) (by norm_num)
    · rw [abs_of_pos (by linarith : 0 < T - -T)]
      exact le_of_eq (by field_simp; ring)
  have hsize : ∀ x' ∈ Set.Icc (-r) u, ∀ t' : ℝ, |t'| ≤ T →
      ‖muProxy χ m y (pt x' t')‖ ≤ Real.exp (x' * y) / ‖1 + pt x' t'‖ * (3 * y ^ 2) := by
    intro x' hx' t' ht'
    rw [muProxy, norm_mul, norm_div, Complex.norm_eq_abs, Complex.abs_exp,
      show (pt x' t' * y).re = x' * y by simp [pt]]
    exact mul_le_mul_of_nonneg_left (mu_ratio_bound h hx' ht') (by positivity)
  have hside : ∀ t' : ℝ, |t'| = T → ‖H (muProxy χ m y) (-r) u t'‖ ≤ 18 * y ^ 2 / T := by
    intro t' ht'
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => muProxy χ m y (pt x t')) (a := -r) (b := u)
      (C := 3 / T * (3 * y ^ 2)) ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith [h.span] : -r ≤ u)]
      intro x hx'
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx'.2 hy0.le)
      rw [h.scale] at he
      have hw : T ≤ ‖1 + pt x t'‖ := by simpa [pt, ht'] using abs_im_le_abs (1 + pt x t')
      exact (hsize x ⟨hx'.1.le, hx'.2⟩ t' ht'.le).trans (mul_le_mul_of_nonneg_right
        (div_le_div₀ (by norm_num) (by linarith [Real.exp_one_lt_d9]) hp0 hw) (by positivity))
    · rw [abs_of_pos (by linarith [h.span] : 0 < u - -r)]
      exact (mul_le_mul_of_nonneg_left (show u - -r ≤ 2 by linarith [h.span, h.short])
        (by positivity)).trans_eq (by ring)
  have hfar : ‖V (muProxy χ m y) (-r) T‖ ≤ 12 * y ^ 2 / T := by
    have he : Real.exp (-r * y) ≤ 1 / T ^ 2 := by
      rw [neg_mul, Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have hd' := Real.exp_le_exp.mpr h.decay
      rw [two_mul, Real.exp_add, Real.exp_log hp0] at hd'
      rwa [sq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => muProxy χ m y (pt (-r) t)) (a := -T) (b := T)
      (C := (1 / T ^ 2) / (1 / 2) * (3 * y ^ 2)) ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith : -T ≤ T)]
      intro t ht
      refine (hsize (-r) ⟨le_rfl, by linarith [h.pos, h.span]⟩ t
        (abs_le.mpr ⟨ht.1.le, ht.2⟩)).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) he (by norm_num)
        (norm_plus (by linarith [h.short] : -(1 / 2) ≤ -r) t)) (by positivity)
    · rw [abs_of_pos (by linarith : 0 < T - -T)]
      exact le_of_eq (by field_simp; ring)
  have he := norm_sub_le_norm_sub_add_norm_sub (V (muSignal χ y) u T) (V (muProxy χ m y) u T) 0
  rw [sub_zero, sub_zero] at he
  refine he.trans ((add_le_add hcmp le_rfl).trans ?_)
  rw [move_muProxy h, edge]
  have hw := norm_add_le (V (muProxy χ m y) (-r) T)
    (I * (H (muProxy χ m y) (-r) u (-T) - H (muProxy χ m y) (-r) u T))
  rw [norm_mul, norm_I, one_mul] at hw
  have hs := hw.trans (add_le_add hfar ((norm_sub_le _ _).trans
    (add_le_add (hside (-T) (by rw [abs_neg, _root_.abs_of_nonneg (by linarith : 0 ≤ T)]))
      (hside T (_root_.abs_of_nonneg (by linarith : 0 ≤ T))))))
  refine (add_le_add le_rfl hs).trans ?_
  refine (add_le_add (div_le_div₀ (by positivity : (0 : ℝ) ≤ 780 * y ^ 2)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (y_big h)))
    (by linarith : 0 < T) (le_self_pow₀ hp (by decide))) le_rfl).trans_eq ?_
  ring

theorem mu_recover {q m N : ℕ} [NeZero q] {T L b r : ℝ} {χ : DirichletCharacter ℂ q}
    (hb : 0 < b) (hn : 1 ≤ N)
    (h : Data χ m (Real.log N) (1 / Real.log N) T L r)
    (ht : (Real.log N) ^ 3 * ((Real.log N) ^ b) ^ 2 ≤ T)
    (hN : Real.log N * (Real.log N) ^ b ≤ N) :
    ‖muPref χ N‖ ≤ 2988 * scale N b := by
  let y := Real.log N
  let R := y ^ b
  have hy : 2 ≤ y := by
    have he : Box m y T L := ⟨h.param, h.big, h.top⟩
    linarith [y_high he]
  have hp : 0 < y := by linarith
  have hr : 1 ≤ R := Real.one_le_rpow (by linarith) hb.le
  have h2 : 2 ≤ y * R := hy.trans (le_mul_of_one_le_right hp.le hr)
  have hu : 1 / y ≤ 1 := div_le_self zero_le_one (by linarith)
  have h1 := mu_sharp (T := T) χ hn (by positivity : 0 < 1 / y) hu
    (by linarith [TwistModel.high h.param]) (one_div_mul_cancel hp.ne')
    (by positivity : 0 < 1 / (y * R)) (one_div_le_one_div_of_le (by norm_num) h2) (by linarith)
  have h3 := h1.trans ((add_le_add (mu_contour_bound h) le_rfl).trans
    (TwistScale.balance hy hr ht hN))
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < N)] at h3
  exact h3.trans_eq (by unfold UniformTransfer.scale; ring)

theorem muPref_mod_one_norm (χ : DirichletCharacter ℂ 1) (N : ℕ) :
    ‖muPref χ N‖ = |MertensIdentity.S N| := by
  have hχ : χ = 1 := OddProgressions.char_mod_one_eq_one χ
  subst hχ
  have heq : muPref (1 : DirichletCharacter ℂ 1) N = ((MertensIdentity.S N : ℝ) : ℂ) := by
    unfold muPref muTwist MertensIdentity.S LogMoment.partialSum MertensIdentity.mu
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    have hu : IsUnit (n : ZMod 1) := Subsingleton.elim (n : ZMod 1) 1 ▸ isUnit_one
    rw [MulChar.one_apply hu, one_mul, Complex.ofReal_intCast]
  rw [heq, Complex.norm_real, Real.norm_eq_abs]

/-- Unconditional Siegel-Walfisz theorem for twisted Moebius sums `muPref χ N` across ALL
    primitive characters `χ mod r` (`1 ≤ r ≤ (log N)^c`, including `r = 1`). -/
theorem primitive_mobius_siegel_walfisz {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 0 < r → (r : ℝ) ≤ (Real.log N) ^ c →
      ∀ χ : DirichletCharacter ℂ r, IsPrimitive χ → ‖muPref χ N‖ ≤ H * scale N b := by
  have he : 0 < 1 / (88 * c) := by positivity
  have hs : c * (1 / (88 * c)) < 1 / 44 := by
    rw [show c * (1 / (88 * c)) = 1 / 88 by field_simp; ring]; norm_num
  obtain ⟨D, hD, hS⟩ := full_siegel_lower _ he
  obtain ⟨C₁, hC₁, h₁⟩ := MertensBootstrap.all PsiFromMobius.quantitative b
  let H := max C₁ 2988
  have hH : 0 ≤ H := le_trans hC₁ (le_max_left _ _)
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨H, hH, ?_⟩
  filter_upwards [h₁, TwistThreshold.wide_scales hb hc, TwistScale.scales hb hc,
    hu.eventually (Paper7Siegel.compare he hD hs), absorb b]
    with N ht₁ hw_sc hnr_sc hcmp h0
  have hs_nn : 0 ≤ scale N b := by
    have : 0 < Real.log N := by linarith [h0.2.1]
    unfold UniformTransfer.scale; positivity
  intro r hr hrc χ hχ
  rcases eq_or_lt_of_le (show 1 ≤ r from hr) with rfl | hr2
  · rw [muPref_mod_one_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn)
  · letI : NeZero r := ⟨by omega⟩
    have hne : χ ≠ 1 := by
      rintro rfl
      have hcond := (isPrimitive_def (1 : DirichletCharacter ℂ r)).mp hχ
      rw [conductor_one (by omega : r ≠ 0)] at hcond
      omega
    by_cases hsq : χ ^ 2 = 1
    · obtain ⟨m, T, B, hbox, hlogT, hqT, hsT, hNT, hn1⟩ := hw_sc
      have hp : 0 < Real.log N := by linarith [h0.2.1]
      have hL : 1 / TwistThreshold.root (Real.log N) ≤ ‖LFunction χ 1‖ :=
        (hcmp r hr hrc).trans (hS r χ ⟨hr2, hχ, hsq⟩)
      have hdata := TwistThreshold.data hbox (TwistThreshold.power hp) hlogT
        (hrc.trans hqT) hne hL
      exact (mu_recover hb hn1 hdata hsT hNT).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)
    · obtain ⟨m, T, L, hbox, hqT, hsT, hNT, hn1⟩ := hnr_sc
      have hdata := TwistDecay.data hbox (hrc.trans hqT) hsq
      exact (mu_recover hb hn1 hdata hsT hNT).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn)

/- ### 3. `q`-Smooth Lifting from Primitive Characters to ALL Characters (`1 ≤ q ≤ (log N)^c`) -/

def avoidPrimesSum {r : ℕ} (χ : DirichletCharacter ℂ r) (F : Finset ℕ) (u : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 u).filter (fun m => ∀ p ∈ F, ¬ (p ∣ m)), muTwist χ m

theorem avoidPrimesSum_empty {r : ℕ} (χ : DirichletCharacter ℂ r) (u : ℕ) :
    avoidPrimesSum χ ∅ u = muPref χ u := by
  unfold avoidPrimesSum muPref
  congr 1
  ext m; simp

theorem avoidPrimesSum_zero {r : ℕ} (χ : DirichletCharacter ℂ r) (F : Finset ℕ) :
    avoidPrimesSum χ F 0 = 0 := by
  unfold avoidPrimesSum
  have hem : (Icc 1 0).filter (fun m => ∀ p ∈ F, ¬ (p ∣ m)) = ∅ := by
    ext m; simp
  rw [hem, sum_empty]

theorem avoidPrimesSum_insert_rec {r : ℕ} (χ : DirichletCharacter ℂ r)
    {F : Finset ℕ} (hF : ∀ l ∈ F, l.Prime) {p : ℕ} (hp : p.Prime) (hpF : p ∉ F) (u : ℕ) :
    avoidPrimesSum χ (insert p F) u =
      avoidPrimesSum χ F u + χ p * avoidPrimesSum χ (insert p F) (u / p) := by
  let S_F := (Icc 1 u).filter (fun m => ∀ l ∈ F, ¬ (l ∣ m))
  let S_ins := (Icc 1 u).filter (fun m => ∀ l ∈ insert p F, ¬ (l ∣ m))
  have hpart : S_F = S_ins ∪ (S_F.filter (fun m => p ∣ m)) := by
    ext m
    simp only [S_F, S_ins, mem_union, mem_filter, mem_insert, forall_eq_or_imp]
    constructor
    · intro h
      by_cases hpm : p ∣ m
      · exact Or.inr ⟨h, hpm⟩
      · exact Or.inl ⟨h.1, hpm, h.2⟩
    · rintro (⟨h1, _, h2⟩ | ⟨h, _⟩)
      · exact ⟨h1, h2⟩
      · exact h
  have hdisj : Disjoint S_ins (S_F.filter (fun m => p ∣ m)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    have hnp : ¬ (p ∣ m) := (mem_filter.mp h1).2 p (mem_insert_self p F)
    exact hnp (mem_filter.mp h2).2
  have hSF_sum : avoidPrimesSum χ F u =
      avoidPrimesSum χ (insert p F) u + ∑ m ∈ S_F.filter (fun m => p ∣ m), muTwist χ m := by
    unfold avoidPrimesSum
    change (∑ m ∈ S_F, muTwist χ m) = (∑ m ∈ S_ins, muTwist χ m) + _
    conv_lhs => rw [hpart, sum_union hdisj]
  let K_ins := (Icc 1 (u / p)).filter (fun k => ∀ l ∈ insert p F, ¬ (l ∣ k))
  have hdiv_sum : (∑ m ∈ S_F.filter (fun m => p ∣ m), muTwist χ m) =
      -χ p * ∑ k ∈ K_ins, muTwist χ k := by
    let S_good := (S_F.filter (fun m => p ∣ m)).filter (fun m => ¬ (p ^ 2 ∣ m))
    have hdrop_sq : (∑ m ∈ S_F.filter (fun m => p ∣ m), muTwist χ m) =
        ∑ m ∈ S_good, muTwist χ m := by
      symm; apply sum_subset (filter_subset _ _)
      intro m hm hnot
      rw [mem_filter] at hnot
      have hp2 : p ^ 2 ∣ m := by by_contra h; exact hnot ⟨hm, h⟩
      have hns : ¬ Squarefree m := fun hsf =>
        hp.ne_one (Nat.isUnit_iff.mp (hsf p (by rwa [← sq])))
      unfold muTwist
      rw [moebius_eq_zero_of_not_squarefree hns]; simp
    rw [hdrop_sq, mul_sum]
    refine sum_bij' (fun m _ => m / p) (fun k _ => p * k) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      dsimp only
      simp only [S_good, S_F, mem_filter] at hm
      obtain ⟨⟨⟨hmI, hmF⟩, hpm⟩, hnp2⟩ := hm
      obtain ⟨hm1, hmu⟩ := mem_Icc.mp hmI
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hpm) hp.pos,
        Nat.div_le_div_right hmu⟩, ?_⟩
      intro l hl hld
      rcases mem_insert.mp hl with rfl | hlF
      · exact hnp2 (by rw [sq, ← hm_eq]; exact Nat.mul_dvd_mul_left l hld)
      · exact hmF l hlF (hm_eq ▸ dvd_mul_of_dvd_right hld p)
    · intro k hk
      dsimp only
      obtain ⟨hkI, hk_ins⟩ := mem_filter.mp hk
      obtain ⟨hk1, hku⟩ := mem_Icc.mp hkI
      have hnpk : ¬ (p ∣ k) := hk_ins p (mem_insert_self p F)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hk1, ?_⟩, ?_⟩, dvd_mul_right p k⟩, ?_⟩
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hku
      · intro l hlF hld
        rcases (hF l hlF).dvd_mul.mp hld with hlp | hlk
        · have heq := ((Nat.dvd_prime hp).mp hlp).resolve_left (hF l hlF).ne_one
          exact hpF (heq ▸ hlF)
        · exact hk_ins l (mem_insert_of_mem hlF) hlk
      · intro hp2
        rw [sq] at hp2
        exact hnpk ((Nat.mul_dvd_mul_iff_left hp.pos).mp hp2)
    · intro m hm
      dsimp only
      exact Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hm).1).2
    · intro k _
      dsimp only
      exact Nat.mul_div_right k hp.pos
    · intro m hm
      dsimp only
      simp only [S_good, S_F, mem_filter] at hm
      obtain ⟨⟨_, hpm⟩, hnp2⟩ := hm
      have hm_eq : p * (m / p) = m := Nat.mul_div_cancel' hpm
      have hnpk : ¬ (p ∣ m / p) := fun hpk =>
        hnp2 (by rw [sq, ← hm_eq]; exact Nat.mul_dvd_mul_left p hpk)
      have hcop : Nat.Coprime p (m / p) := hp.coprime_iff_not_dvd.mpr hnpk
      have hmu_mul : moebius m = -moebius (m / p) := by
        conv_lhs => rw [← hm_eq]
        rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hcop,
          moebius_apply_prime hp]
        ring
      have hchar_mul : χ m = χ p * χ (m / p) := by
        conv_lhs => rw [← hm_eq]
        rw [Nat.cast_mul, map_mul]
      have hmu_c : (moebius m : ℂ) = -(moebius (m / p) : ℂ) := by
        exact_mod_cast hmu_mul
      unfold muTwist
      rw [hchar_mul, hmu_c]
      ring
  change _ = _ + χ p * (∑ k ∈ K_ins, muTwist χ k)
  rw [hdiv_sum] at hSF_sum
  linear_combination -hSF_sum

theorem avoidPrimesSum_insert_bound {r N : ℕ} (χ : DirichletCharacter ℂ r)
    {F : Finset ℕ} (hF : ∀ l ∈ F, l.Prime) {p : ℕ} (hp : p.Prime) (hpF : p ∉ F)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hbound : ∀ u ≤ N, ‖avoidPrimesSum χ F u‖ ≤ C₁ * (u : ℝ) + C₂ * Real.sqrt u) :
    ∀ u ≤ N, ‖avoidPrimesSum χ (insert p F) u‖ ≤
      (2 * C₁) * (u : ℝ) + (4 * C₂) * Real.sqrt u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro huN
    rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hu_pos
    · rw [avoidPrimesSum_zero, norm_zero]; simp
    · have hdiv_lt : u / p < u := Nat.div_lt_self hu_pos hp.one_lt
      have hdiv_le : u / p ≤ N := hdiv_lt.le.trans huN
      rw [avoidPrimesSum_insert_rec χ hF hp hpF u]
      have htri : ‖avoidPrimesSum χ F u + χ p * avoidPrimesSum χ (insert p F) (u / p)‖ ≤
          ‖avoidPrimesSum χ F u‖ + ‖avoidPrimesSum χ (insert p F) (u / p)‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
      refine htri.trans ((add_le_add (hbound u huN) (ih (u / p) hdiv_lt hdiv_le)).trans ?_)
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < p := by linarith
      have hq_le : ((u / p : ℕ) : ℝ) ≤ (u : ℝ) / p :=
        Nat.cast_div_le (m := u) (n := p)
      have hlin : C₁ * (u : ℝ) + 2 * C₁ * ((u / p : ℕ) : ℝ) ≤ (2 * C₁) * (u : ℝ) := by
        have h1 : 2 * C₁ * ((u / p : ℕ) : ℝ) ≤ 2 * C₁ * ((u : ℝ) / p) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
        have h2 : (u : ℝ) / p ≤ (u : ℝ) / 2 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg u) (by norm_num) hp2
        nlinarith
      have hsq_part : C₂ * Real.sqrt u + 4 * C₂ * Real.sqrt ((u / p : ℕ) : ℝ) ≤
          (4 * C₂) * Real.sqrt u := by
        have hs1 : Real.sqrt ((u / p : ℕ) : ℝ) ≤ Real.sqrt u / Real.sqrt p := by
          rw [← Real.sqrt_div (Nat.cast_nonneg u)]
          exact Real.sqrt_le_sqrt hq_le
        have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
        have h43 : (4 : ℝ) ≤ 3 * Real.sqrt p := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
            ← Real.sqrt_sq (by positivity : 0 ≤ 3 * Real.sqrt p)]
          apply Real.sqrt_le_sqrt
          rw [mul_pow, Real.sq_sqrt hp_pos.le]
          nlinarith
        have hs2 : Real.sqrt u / Real.sqrt p ≤ (3 / 4) * Real.sqrt u := by
          rw [div_le_iff₀ hsp_pos]
          nlinarith [Real.sqrt_nonneg u]
        have hs3 : 4 * C₂ * Real.sqrt ((u / p : ℕ) : ℝ) ≤
            4 * C₂ * ((3 / 4) * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left (hs1.trans hs2) (by positivity)
        linarith
      linarith

theorem avoidPrimesSum_finset_bound {r N : ℕ} (χ : DirichletCharacter ℂ r)
    (F : Finset ℕ) (hF : ∀ l ∈ F, l.Prime)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h0 : ∀ u ≤ N, ‖muPref χ u‖ ≤ C₁ * (u : ℝ) + C₂ * Real.sqrt u) :
    ∀ u ≤ N, ‖avoidPrimesSum χ F u‖ ≤
      ((2 : ℝ) ^ F.card * C₁) * (u : ℝ) + ((4 : ℝ) ^ F.card * C₂) * Real.sqrt u := by
  induction F using Finset.induction_on with
  | empty =>
    intro u hu
    simpa [avoidPrimesSum_empty] using h0 u hu
  | @insert p F hpF ih =>
    have hp : p.Prime := hF p (mem_insert_self p F)
    have hF' : ∀ l ∈ F, l.Prime := fun l hl => hF l (mem_insert_of_mem hl)
    have hstep := avoidPrimesSum_insert_bound χ hF' hp hpF
      (by positivity : 0 ≤ (2 : ℝ) ^ F.card * C₁)
      (by positivity : 0 ≤ (4 : ℝ) ^ F.card * C₂) (ih hF')
    intro u hu
    rw [card_insert_of_not_mem hpF, pow_succ', pow_succ']
    simpa [mul_assoc] using hstep u hu

theorem muPref_changeLevel_eq {q r : ℕ} (hq : 0 < q) (hd : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (N : ℕ) :
    muPref (changeLevel hd ψ) N = avoidPrimesSum ψ q.primeFactors N := by
  unfold muPref avoidPrimesSum
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hcop : Nat.Coprime q n
  · have hall : ∀ p ∈ q.primeFactors, ¬ (p ∣ n) := by
      intro p hp hpn
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpq := Nat.dvd_of_mem_primeFactors hp
      exact hp_pr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq hpn))
    rw [if_pos hall]
    have hu := (ZMod.isUnit_iff_coprime n q).mpr hcop.symm
    have he : changeLevel hd ψ (n : ZMod q) = ψ (n : ZMod r) := by
      rw [← hu.unit_spec, changeLevel_eq_cast_of_dvd, hu.unit_spec, ZMod.cast_natCast hd]
    unfold muTwist
    rw [he]
  · obtain ⟨p, hp, hpq, hpn⟩ := BadModulus.common_prime hcop
    have hnall : ¬ (∀ l ∈ q.primeFactors, ¬ (l ∣ n)) := fun hall =>
      hall p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩) hpn
    rw [if_neg hnall]
    have hu : ¬ IsUnit (n : ZMod q) :=
      fun e => hcop ((ZMod.isUnit_iff_coprime n q).mp e).symm
    unfold muTwist
    rw [MulChar.map_nonunit _ hu, zero_mul]

theorem muPref_trivial_le {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℕ) :
    ‖muPref χ u‖ ≤ u := by
  unfold muPref
  refine (norm_sum_le _ _).trans ?_
  calc (∑ n ∈ Icc 1 u, ‖muTwist χ n‖)
      ≤ ∑ _n ∈ Icc 1 u, (1 : ℝ) := sum_le_sum fun n _ => muTwist_norm_le χ n
    _ = u := by simp

theorem two_pow_primeFactors_le {q : ℕ} (hq : 0 < q) :
    2 ^ q.primeFactors.card ≤ q := by
  rw [← Finset.prod_const]
  exact (Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
    (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

theorem four_pow_primeFactors_le {q : ℕ} (hq : 0 < q) :
    4 ^ q.primeFactors.card ≤ q ^ 2 := by
  have h2 := two_pow_primeFactors_le hq
  calc 4 ^ q.primeFactors.card
      = (2 ^ q.primeFactors.card) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    _ ≤ q ^ 2 := Nat.pow_le_pow_left h2 2

/-- Unconditional Siegel-Walfisz theorem in ZFC for twisted Moebius sums `muPref χ N` across
    ALL moduli `1 ≤ q ≤ (log N)^c` and ALL Dirichlet characters `χ mod q` (primitive or not). -/
theorem all_char_mobius_siegel_walfisz {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log N) ^ c →
      ∀ χ : DirichletCharacter ℂ q, ‖muPref χ N‖ ≤ H * scale N b := by
  have hbc : 0 < b + c := by positivity
  obtain ⟨H₀, hH₀, hprim⟩ := primitive_mobius_siegel_walfisz hbc (by positivity : 0 < 2 * c)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hprim
  let H := (2 : ℝ) ^ (b + c) * H₀ + 1
  refine ⟨H, by unfold H; positivity, ?_⟩
  filter_upwards [absorb b, eventually_ge_atTop (max 1 (N₀ * N₀)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)),
    SquareScales.margin (2 * c + b) (1 / 4) (by norm_num)] with N h0 hNN hl4 hmarg
  change 4 ≤ Real.log N at hl4
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hNN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl_pos : 0 < Real.log N := by linarith
  intro q hq hqc χ
  let r := χ.conductor
  let ψ := χ.primitiveCharacter
  have hr_dvd : r ∣ q := χ.conductor_dvd_level
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hq
  have hr_le_q : r ≤ q := Nat.le_of_dvd hq hr_dvd
  have hrc : (r : ℝ) ≤ (Real.log N) ^ c :=
    (by exact_mod_cast hr_le_q : (r : ℝ) ≤ q).trans hqc
  have hχ_eq : changeLevel hr_dvd ψ = χ := χ.factorsThrough_conductor.eq_changeLevel.symm
  rw [← hχ_eq, muPref_changeLevel_eq hq hr_dvd ψ N]
  let C₁ : ℝ := (2 : ℝ) ^ (b + c) * H₀ / (Real.log N) ^ (b + c)
  let C₂ : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hbase : ∀ u ≤ N, ‖muPref ψ u‖ ≤ C₁ * (u : ℝ) + C₂ * Real.sqrt u := by
    intro u hu
    by_cases hs : u ≤ Nat.sqrt N
    · refine (muPref_trivial_le ψ u).trans ?_
      refine le_add_of_nonneg_of_le (by positivity) ?_
      have hu2 : (u : ℝ) * (u : ℝ) ≤ N := by
        exact_mod_cast (Nat.mul_le_mul hs hs).trans (Nat.sqrt_le N)
      have hsq_u : Real.sqrt u * Real.sqrt u = (u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg u)
      have hu_sqrtN : Real.sqrt u ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (u : ℝ) ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg u)]
          exact Real.sqrt_le_sqrt (by simpa [sq] using hu2)
        have h2 : Real.sqrt (Real.sqrt N) = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
          norm_num
        rw [← h2]
        exact Real.sqrt_le_sqrt h1
      calc (u : ℝ) = Real.sqrt u * Real.sqrt u := hsq_u.symm
        _ ≤ C₂ * Real.sqrt u := mul_le_mul_of_nonneg_right hu_sqrtN (Real.sqrt_nonneg u)
    · have htx := lt_of_not_ge hs
      have hu_ge : N₀ ≤ u := by
        by_contra h_not
        have he := lt_of_not_ge h_not
        exact not_le_of_gt (Nat.sqrt_lt.mp htx)
          ((Nat.mul_le_mul he.le he.le).trans ((le_max_right _ _).trans hNN))
      obtain ⟨hl_u1, _⟩ := BVSmall.late hl4 hN1 htx hu hbc hc
      have hprim_u := hN₀ u hu_ge r hr_pos (hrc.trans hl_u1) ψ χ.primitiveCharacter_isPrimitive
      refine le_add_of_le_of_nonneg (hprim_u.trans ?_) (by positivity)
      have hlog_le : Real.log N ≤ 2 * Real.log u := by
        have he := Real.log_le_log hN_pos
          (show (N : ℝ) ≤ (u : ℝ) ^ 2 by rw [sq]; exact_mod_cast (Nat.sqrt_lt.mp htx).le)
        rwa [Real.log_pow, Nat.cast_ofNat] at he
      have hlu_pos : 0 < Real.log u := by linarith
      have hrpow_le : (Real.log N) ^ (b + c) ≤ (2 : ℝ) ^ (b + c) * (Real.log u) ^ (b + c) := by
        calc (Real.log N) ^ (b + c)
            ≤ (2 * Real.log u) ^ (b + c) := Real.rpow_le_rpow hl_pos.le hlog_le hbc.le
          _ = (2 : ℝ) ^ (b + c) * (Real.log u) ^ (b + c) :=
              Real.mul_rpow (by norm_num) hlu_pos.le
      unfold C₁ UniformTransfer.scale
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ H₀ * (u : ℝ))
      linarith
  have hF_pr : ∀ l ∈ q.primeFactors, l.Prime := fun _ hl => Nat.prime_of_mem_primeFactors hl
  have hfin := avoidPrimesSum_finset_bound ψ q.primeFactors hF_pr hC₁ hC₂ hbase N le_rfl
  refine hfin.trans ?_
  have h2q : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by
    exact_mod_cast two_pow_primeFactors_le hq
  have h4q : ((4 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) ^ 2 := by
    exact_mod_cast four_pow_primeFactors_le hq
  have hterm1 : ((2 : ℝ) ^ q.primeFactors.card * C₁) * (N : ℝ) ≤
      (2 : ℝ) ^ (b + c) * H₀ * scale N b := by
    have hq_c : (2 : ℝ) ^ q.primeFactors.card ≤ (Real.log N) ^ c := h2q.trans hqc
    calc ((2 : ℝ) ^ q.primeFactors.card * C₁) * (N : ℝ)
        ≤ ((Real.log N) ^ c * C₁) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_c hC₁) (Nat.cast_nonneg N)
      _ = (2 : ℝ) ^ (b + c) * H₀ * scale N b := by
          unfold C₁ UniformTransfer.scale
          rw [add_comm b c, Real.rpow_add hl_pos]
          field_simp
          ring
  have hterm2 : ((4 : ℝ) ^ q.primeFactors.card * C₂) * Real.sqrt N ≤ 1 * scale N b := by
    have hq2 : (4 : ℝ) ^ q.primeFactors.card ≤ (Real.log N) ^ (2 * c) := by
      refine h4q.trans ?_
      calc (q : ℝ) ^ 2 ≤ ((Real.log N) ^ c) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg q) hqc 2
        _ = (Real.log N) ^ (2 * c) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hl_pos.le]
            ring_nf
    have hN_pow : (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      norm_num
    have hm1 : (Real.log N) ^ (2 * c + b) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      unfold SquareScales.root at hmarg
      have : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    rw [one_mul]
    unfold C₂ UniformTransfer.scale
    rw [le_div_iff₀ (by positivity)]
    calc ((4 : ℝ) ^ q.primeFactors.card * (N : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt N * (Real.log N) ^ b
        ≤ ((Real.log N) ^ (2 * c) * (N : ℝ) ^ (1 / 4 : ℝ)) * Real.sqrt N * (Real.log N) ^ b := by
          gcongr
      _ = ((N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N) * ((Real.log N) ^ (2 * c) * (Real.log N) ^ b) := by
          ring
      _ = ((N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N) * (Real.log N) ^ (2 * c + b) := by
          rw [Real.rpow_add hl_pos]
      _ ≤ ((N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt N) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = (N : ℝ) := hN_pow
  unfold H
  rw [add_mul]
  exact add_le_add hterm1 hterm2

/-- Uniform prefix form of `all_char_mobius_siegel_walfisz` across all `t ≤ M` and all
    characters `χ mod q` (`1 ≤ q ≤ (log M)^c`). -/
theorem all_char_mobius_prefix_sw {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ M : ℕ in atTop, ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log M) ^ c →
      ∀ χ : DirichletCharacter ℂ q, ∀ t : ℕ, t ≤ M → ‖muPref χ t‖ ≤ H * scale M b := by
  obtain ⟨H₀, hH₀, hsw⟩ := all_char_mobius_siegel_walfisz hb (by positivity : 0 < 2 * c)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsw
  refine ⟨1 + H₀ * (2 : ℝ) ^ b, by positivity, ?_⟩
  filter_upwards [absorb b, eventually_ge_atTop (max 1 (N₀ * N₀)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ))] with M hx hnx hl4
  change 4 ≤ Real.log M at hl4
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hnx
  have hs_nn : 0 ≤ scale M b := by
    have : 0 < Real.log M := by linarith
    unfold UniformTransfer.scale; positivity
  intro q hq hqc χ t ht
  by_cases hs : t ≤ Nat.sqrt M
  · have htriv : ‖muPref χ t‖ ≤ minorCost M := by
      refine (muPref_trivial_le χ t).trans ?_
      have he : (t : ℝ) ≤ Nat.sqrt M := by exact_mod_cast hs
      apply he.trans
      rw [minorCost, mul_comm 16, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith [hx.2.1])
    exact (htriv.trans hx.2.2).trans
      (le_mul_of_one_le_left hs_nn (le_add_of_nonneg_right (by positivity)))
  · have htx := lt_of_not_ge hs
    have hge : N₀ ≤ t := by
      by_contra h_not
      have he := lt_of_not_ge h_not
      exact not_le_of_gt (Nat.sqrt_lt.mp htx)
        ((Nat.mul_le_mul he.le he.le).trans ((le_max_right _ _).trans hnx))
    obtain ⟨h1, h2⟩ := BVSmall.late hl4 hM1 htx ht hb hc
    refine (hN₀ t hge q hq (hqc.trans h1) χ).trans ?_
    refine (mul_le_mul_of_nonneg_left h2 hH₀).trans ?_
    linarith

end

#print axioms full_siegel_lower
#print axioms unconditional_siegel_walfisz
#print axioms unconditional_full_bv
#print axioms primitive_mobius_siegel_walfisz
#print axioms all_char_mobius_siegel_walfisz
#print axioms all_char_mobius_prefix_sw
end GoldbachZfcReduction.Paper7FullSiegelWalfisz
