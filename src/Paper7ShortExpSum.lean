import Paper7ShortIntervalTails

/- Paper 7 Tail Clearance, Module 6 (`Paper7ShortExpSum.lean`):
   Complete unconditional ZFC proof of full-circle uniform exponential-sum cancellation
   for the odd-supported pre-sieved composite Goldbach sequence `f_R^{odd}` (`Paper 7`,
   Theorem 1.5(ii), lines 219 and 390):
   - `divisor_sum_phase_exchange`: exact divisor-multiple phase exchange on `Icc 1 u`.
   - `minor_vonMangoldt_Icc_bound`: minor-arc Vaughan decomposition bound for `vonMangoldt`.
   - `odd_sieved_divisor_representation`: 5-tuple LCM divisor representation with `2 * B_ψ * τ(d)^5`
     coefficient envelope for odd-restricted squarefree-sieved Type-I weights.
   - `fiber_high_sqfactor_tail_complex`: complex-phase wrapper for high square-factor truncation.
   - `unconditional_odd_presieved_composite_exp_sum_bound` &
     `unconditional_odd_presieved_strict_composite_exp_sum_bound`:
     `sup_{α ∈ ℝ} ‖S_{f_R^{odd}}(α)‖ ≪_B X₀ / (log X₀)^B` uniformly across `0 ≤ H ≤ X₀`
     with exact zero major-arc main term. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GoldbachZfcReduction.Paper7ShortExpSum
noncomputable section
open Finset Filter Real ArithmeticFunction
open UniformTransfer SquareScales ReflectionWave
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge BVCharacter
open VaughanIdentity VaughanDivisors DivisorTail Paper7Series
open PresievedFormula Paper7VaughanMu Paper7PresievedKernel Paper7BilateralComposite
open Paper7FullSiegelWalfisz Paper7FullDavenport
open Paper7KernelContinuum Paper7BilateralUnconditional
open Paper7ShortInterval Paper7ShortIntervalTails
open scoped Classical ComplexConjugate

/-- Exact divisor-multiple phase exchange on `Icc 1 u`. -/
theorem divisor_sum_phase_exchange {D_max u : ℕ} (C_div : ℕ → ℝ) (α : ℝ) :
    (∑ n ∈ Icc 1 u, (((∑ d ∈ Icc 1 D_max, if d ∣ n then C_div d else 0) : ℝ) : ℂ) *
      phase ((n : ℝ) * α)) =
    ∑ d ∈ Icc 1 D_max, ((C_div d : ℝ) : ℂ) *
      ∑ k ∈ Icc 1 (u / d), phase (((k * d : ℕ) : ℝ) * α) := by
  have h1 : (∑ n ∈ Icc 1 u, (((∑ d ∈ Icc 1 D_max, if d ∣ n then C_div d else 0) : ℝ) : ℂ) *
      phase ((n : ℝ) * α)) =
      ∑ d ∈ Icc 1 D_max, ∑ n ∈ (Icc 1 u).filter (fun n => d ∣ n),
        ((C_div d : ℝ) : ℂ) * phase ((n : ℝ) * α) := by
    simp_rw [Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [h1]
  refine sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [mul_sum]
  refine sum_bij' (fun n _ => n / d) (fun k _ => k * d) ?_ ?_ ?_ ?_ ?_
  · intro n hn; dsimp only
    obtain ⟨hnI, hdvd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnu⟩ := mem_Icc.mp hnI
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd1, Nat.div_le_div_right hnu⟩
  · intro k hk; dsimp only
    obtain ⟨hk1, hku⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk1 hd1, (Nat.le_div_iff_mul_le hd1).mp hku⟩,
      dvd_mul_left d k⟩
  · intro n hn; dsimp only; exact Nat.div_mul_cancel (mem_filter.mp hn).2
  · intro k _; dsimp only; exact Nat.mul_div_left k hd1
  · intro n hn; dsimp only; rw [Nat.div_mul_cancel (mem_filter.mp hn).2]

/-- Complex-phase wrapper for `fiber_high_sqfactor_tail`. -/
theorem fiber_high_sqfactor_tail_complex {X X_p Z₀ : ℕ} {C₀ : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hZ1 : 1 ≤ Z₀) (hZX : Z₀ ≤ X) (hXp_X : X_p ≤ X) (hC₀ : 0 ≤ C₀)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 X_p)
    (F : ℕ → ℝ) (hF : ∀ m ∈ s, |F m| ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * (tau m) ^ 4)
    (Φ : ℕ → ℂ) (hΦ : ∀ m ∈ s, ‖Φ m‖ ≤ 1) :
    ‖∑ m ∈ s, ((F m * ((if Squarefree m then (1 : ℝ) else 0) -
      ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) : ℝ) : ℂ) * Φ m‖ ≤
      2 * C₀ * (2 : ℝ) ^ 272 * ((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274 := by
  let Δ (m : ℕ) : ℝ :=
    (if Squarefree m then (1 : ℝ) else 0) -
      ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0
  have hre_bd : ∀ m ∈ s, |F m * (Φ m).re| ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * (tau m) ^ 4 := by
    intro m hm
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (((Complex.abs_re_le_abs (Φ m)).trans_eq (Complex.norm_eq_abs _).symm).trans (hΦ m hm))).trans (hF m hm)
  have him_bd : ∀ m ∈ s, |F m * (Φ m).im| ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * (tau m) ^ 4 := by
    intro m hm
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (((Complex.abs_im_le_abs (Φ m)).trans_eq (Complex.norm_eq_abs _).symm).trans (hΦ m hm))).trans (hF m hm)
  have hre : |(∑ m ∈ s, ((F m * Δ m : ℝ) : ℂ) * Φ m).re| ≤
      C₀ * (2 : ℝ) ^ 272 * ((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274 := by
    have heq : (∑ m ∈ s, ((F m * Δ m : ℝ) : ℂ) * Φ m).re =
        ∑ m ∈ s, (F m * (Φ m).re) * Δ m := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [heq]
    exact fiber_high_sqfactor_tail hl hZ1 hZX hXp_X hC₀ s hs (fun m => F m * (Φ m).re) hre_bd
  have him : |(∑ m ∈ s, ((F m * Δ m : ℝ) : ℂ) * Φ m).im| ≤
      C₀ * (2 : ℝ) ^ 272 * ((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274 := by
    have heq : (∑ m ∈ s, ((F m * Δ m : ℝ) : ℂ) * Φ m).im =
        ∑ m ∈ s, (F m * (Φ m).im) * Δ m := by
      rw [Complex.im_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    rw [heq]
    exact fiber_high_sqfactor_tail hl hZ1 hZX hXp_X hC₀ s hs (fun m => F m * (Φ m).im) him_bd
  rw [Complex.norm_eq_abs]
  exact (Complex.abs_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans_eq (by ring))

/-- Minor-arc Vaughan decomposition bound for `∑_{n=1}^t Λ(n) e(n α)`. -/
theorem minor_vonMangoldt_Icc_bound
    {M U₀ q Q t : ℕ} {a : ℤ} {α : ℝ}
    (hM : 3 ≤ M) (hU : 1 ≤ U₀) (hU2M : U₀ * U₀ ≤ M) (htM : t ≤ M)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (hQM : Q ≤ M)
    (hDQ : 4 * (U₀ * U₀) ≤ Q) (hWU_Q : 4 * (M / U₀ + 1) ≤ Q)
    (hcop : Nat.Coprime a.natAbs q)
    (happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Q)) :
    ‖∑ n ∈ Icc 1 t, ((vonMangoldt n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
      (U₀ : ℝ) * Real.log (M : ℝ) +
      14 * Real.log (M : ℝ) * (Nat.log 2 M + 1 : ℝ) *
        Real.sqrt ((2 : ℝ) ^ 1028 * (H M) ^ 1025 *
          (4 * (M : ℝ) ^ 2 / q + 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ))) +
      Real.log (M : ℝ) * (Nat.log 2 M + 1 : ℝ) *
        Real.sqrt (32 * (M : ℝ) * (H M) ^ 4 *
          (2 * ((M / U₀ : ℕ) : ℝ) + 4 * (M : ℝ) / q +
            8 * ((M / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) := by
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg M
  have hUM : U₀ ≤ M := (Nat.le_mul_of_pos_right U₀ hU).trans hU2M
  have hUQ : 4 * U₀ ≤ Q := (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right U₀ hU)).trans hDQ
  let Sqrt_I : ℝ := Real.sqrt ((2 : ℝ) ^ 1028 * (H M) ^ 1025 *
    (4 * (M : ℝ) ^ 2 / q + 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ)))
  have hSqrt_U_le : Real.sqrt ((2 : ℝ) ^ 1028 * (H M) ^ 1025 *
      (4 * (M : ℝ) ^ 2 / q + 8 * (U₀ : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ))) ≤ Sqrt_I := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (pow_nonneg (hpos M) 1025))
    have hU_U2 : (U₀ : ℝ) ≤ ((U₀ * U₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right U₀ hU
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have h8U : 8 * (U₀ : ℝ) * (M : ℝ) ≤ 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_U2 (by norm_num)) hM_nn
    linarith only [h8U]
  have hSqrt_ge1 : 1 ≤ (Nat.log 2 M + 1 : ℝ) * Sqrt_I := by
    have h1 : (1 : ℝ) ≤ Nat.log 2 M + 1 := by exact_mod_cast Nat.succ_pos _
    have hHM1 : 1 ≤ H M := by unfold H; linarith [Real.log_natCast_nonneg M]
    have hrad1 : (1 : ℝ) ≤ (2 : ℝ) ^ 1028 * (H M) ^ 1025 *
        (4 * (M : ℝ) ^ 2 / q + 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ)) := by
      have hqM1 : (4 : ℝ) ≤ 4 * (q : ℝ) * (M : ℝ) := by
        have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hM1R : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
        nlinarith
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ 1028 * (H M) ^ 1025 :=
        one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hHM1)
      have hsum_ge1 : (1 : ℝ) ≤ 4 * (M : ℝ) ^ 2 / q + 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M : ℝ) +
          4 * (q : ℝ) * (M : ℝ) := by
        have : 0 ≤ 4 * (M : ℝ) ^ 2 / q + 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M : ℝ) := by positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le hpow1 hsum_ge1
    exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.mpr hrad1)
  have hlog2_U : (Nat.log 2 U₀ + 1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hUM) 1
  have hlog2_U2 : (Nat.log 2 (U₀ * U₀) + 1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hU2M) 1
  by_cases ht1 : 1 ≤ t
  · have hv_split : ∀ n ∈ Icc 1 t,
        vonMangoldt n =
          smallLambda U₀ n + (smallMu U₀ * ArithmeticFunction.log) n -
            (mixed U₀ U₀ * ζ) n + (longMu U₀ * longLambda U₀) n := fun n _ =>
      congrArg (fun f : AF => f n) (VaughanIdentity.decomposition U₀ U₀)
    have hsum4 : (∑ n ∈ Icc 1 t, ((vonMangoldt n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
        (∑ n ∈ Icc 1 t, ((smallLambda U₀ n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 t, (((smallMu U₀ * ArithmeticFunction.log) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) -
        (∑ n ∈ Icc 1 t, (((mixed U₀ U₀ * ζ) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 t, (((longMu U₀ * longLambda U₀) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) := by
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun n hn => ?_
      rw [hv_split n hn]; push_cast; ring
    rw [hsum4]
    -- 1. `smallLambda U₀`
    have hB1 : ‖∑ n ∈ Icc 1 t, ((smallLambda U₀ n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
        (U₀ : ℝ) * Real.log (M : ℝ) := by
      have hsub : (∑ n ∈ Icc 1 t, ((smallLambda U₀ n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
          ∑ n ∈ (Icc 1 t).filter (fun n => n ≤ U₀),
            ((vonMangoldt n : ℝ) : ℂ) * phase ((n : ℝ) * α) := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ => ?_
        unfold smallLambda; rw [VaughanIdentity.low_apply]
        split_ifs <;> simp
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (Real.log (M : ℝ)) fun n hn => ?_).trans ?_
      · obtain ⟨hnI, _⟩ := mem_filter.mp hn
        obtain ⟨hn1, hnt⟩ := mem_Icc.mp hnI
        rw [norm_mul, ReflectionWave.modulus, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnt.trans htM))
      · rw [nsmul_eq_mul]
        have hc : ((Icc 1 t).filter (fun n => n ≤ U₀)).card ≤ U₀ :=
          (card_le_card (fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
            (mem_filter.mp hn).2⟩)).trans (by simp [Nat.card_Icc])
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlogM_nn
    -- 2. `smallMu U₀ * ArithmeticFunction.log`
    have hB2 : ‖∑ n ∈ Icc 1 t, (((smallMu U₀ * ArithmeticFunction.log) n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
        9 * Real.log (M : ℝ) * (Nat.log 2 M + 1 : ℝ) * Sqrt_I := by
      let c_mu1 (n : ℕ) : ℝ := ∑ d ∈ Icc 1 U₀, if d ∣ n then (moebius d : ℝ) else 0
      let c_mulog (n : ℕ) : ℝ := ∑ d ∈ Icc 1 U₀, if d ∣ n then -(moebius d : ℝ) * Real.log (d : ℝ) else 0
      have htau1 : ∀ d ∈ Icc 1 M, (1 : ℝ) ≤ (tau d) ^ 5 := fun d hd => by
        have h1 : (1 : ℝ) ≤ tau d := by
          unfold tau
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (mem_Icc.mp hd).1; omega)⟩
        exact one_le_pow₀ h1
      have hsplit_n : ∀ n ∈ Icc 1 t,
          (smallMu U₀ * ArithmeticFunction.log) n = Real.log (n : ℝ) * c_mu1 n + c_mulog n := by
        intro n hn
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (fun d k => smallMu U₀ d * ArithmeticFunction.log k)]
        have hset : n.divisors.filter (fun d => d ≤ U₀) = (Icc 1 U₀).filter (fun d => d ∣ n) := by
          ext d; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn1, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, (show n ≠ 0 by omega)⟩, h.1.2⟩⟩
        have h1 : (∑ d ∈ n.divisors, smallMu U₀ d * ArithmeticFunction.log (n / d)) =
            ∑ d ∈ n.divisors.filter (fun d => d ≤ U₀),
              (moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
          rw [sum_filter]
          refine sum_congr rfl fun d _ => ?_
          unfold smallMu; rw [VaughanIdentity.low_apply]
          split_ifs <;> simp [ArithmeticFunction.log_apply]
        rw [h1, hset]
        dsimp [c_mu1, c_mulog]
        rw [← sum_filter, ← sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨hdI, hdvd⟩ := mem_filter.mp hd
        have hd_pos : 0 < d := (mem_Icc.mp hdI).1
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd_pos
        have hlog_sub : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
          have : Real.log (n : ℝ) = Real.log (d : ℝ) + Real.log ((n / d : ℕ) : ℝ) := by
            conv_lhs => rw [← hmul, Nat.cast_mul]
            exact Real.log_mul (by exact_mod_cast hd_pos.ne') (by exact_mod_cast hq_pos.ne')
          linarith
        rw [hlog_sub]; ring
      have hrew2 : (∑ n ∈ Icc 1 t, (((smallMu U₀ * ArithmeticFunction.log) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
          (∑ n ∈ Ioc 1 t, ((Real.log (n : ℝ) : ℝ) : ℂ) * (((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α))) +
          (∑ n ∈ Icc 1 t, ((c_mulog n : ℝ) : ℂ) * phase ((n : ℝ) * α)) := by
        have h0 : (∑ n ∈ Icc 1 t, ((Real.log (n : ℝ) : ℝ) : ℂ) * (((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α))) =
            ∑ n ∈ Ioc 1 t, ((Real.log (n : ℝ) : ℝ) : ℂ) * (((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α)) := by
          symm; apply sum_subset (Ioc_subset_Icc_self)
          intro n hn hnot; rw [mem_Icc] at hn; rw [mem_Ioc] at hnot
          have hn_eq1 : n = 1 := by omega
          subst hn_eq1; simp
        rw [← h0, ← sum_add_distrib]
        refine sum_congr rfl fun n hn => ?_
        rw [hsplit_n n hn]; push_cast; ring
      rw [hrew2]
      have hmulog_bd : ‖∑ n ∈ Icc 1 t, ((c_mulog n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
          Real.log (M : ℝ) * (Nat.log 2 M + 1 : ℝ) * Sqrt_I := by
        dsimp [c_mulog]
        rw [divisor_sum_phase_exchange]
        refine (minor_dyadic_divisor_phase_bound hM hU hUM htM hq hqQ hQM hUQ hcop happrox
          hlogM_nn (fun d => -(moebius d : ℝ) * Real.log (d : ℝ)) fun d hd => ?_).trans ?_
        · obtain ⟨hd1, hdU⟩ := mem_Icc.mp hd
          have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          have hlog_d : |Real.log (d : ℝ)| ≤ Real.log (M : ℝ) := by
            rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1))]
            exact Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdU.trans hUM)
          rw [abs_mul, abs_neg]
          calc |(moebius d : ℝ)| * |Real.log (d : ℝ)|
              ≤ 1 * Real.log (M : ℝ) := mul_le_mul hmu hlog_d (abs_nonneg _) zero_le_one
            _ ≤ Real.log (M : ℝ) * (tau d) ^ 5 := by
                rw [one_mul]
                exact le_mul_of_one_le_right hlogM_nn (htau1 d (mem_Icc.mpr ⟨hd1, hdU.trans hUM⟩))
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hlog2_U hlogM_nn) hSqrt_U_le
            (Real.sqrt_nonneg _) (by positivity)
      have hmu1_pref : ∀ u ∈ Icc 1 t,
          ‖∑ n ∈ Ioc 1 u, ((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
            2 * (Nat.log 2 M + 1 : ℝ) * Sqrt_I := by
        intro u hu
        obtain ⟨hu1, hut⟩ := mem_Icc.mp hu
        have hIcc_split : Icc 1 u = insert 1 (Ioc 1 u) := by
          ext n; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
        have hsum_u : (∑ n ∈ Ioc 1 u, ((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
            (∑ n ∈ Icc 1 u, ((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α)) -
            ((c_mu1 1 : ℝ) : ℂ) * phase ((1 : ℝ) * α) := by
          rw [hIcc_split, sum_insert (by simp), Nat.cast_one]; ring
        rw [hsum_u]
        have hu_bd : ‖∑ n ∈ Icc 1 u, ((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
            (Nat.log 2 M + 1 : ℝ) * Sqrt_I := by
          dsimp [c_mu1]
          rw [divisor_sum_phase_exchange]
          refine (minor_dyadic_divisor_phase_bound hM hU hUM (hut.trans htM) hq hqQ hQM hUQ
            hcop happrox zero_le_one (fun d => (moebius d : ℝ)) fun d hd => ?_).trans ?_
          · obtain ⟨hd1, hdU⟩ := mem_Icc.mp hd
            have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            rw [one_mul]; exact hmu.trans (htau1 d (mem_Icc.mpr ⟨hd1, hdU.trans hUM⟩))
          · rw [one_mul]
            exact mul_le_mul hlog2_U hSqrt_U_le (Real.sqrt_nonneg _) (by positivity)
        have h1_bd : ‖((c_mu1 1 : ℝ) : ℂ) * phase ((1 : ℝ) * α)‖ ≤ 1 := by
          have hc1 : c_mu1 1 = 1 := by
            dsimp [c_mu1]
            have hf1 : (Icc 1 U₀).filter (fun d => d ∣ 1) = {1} := by
              ext d; simp only [mem_filter, mem_Icc, Nat.dvd_one, mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
            rw [← sum_filter, hf1, sum_singleton, moebius_apply_one, Int.cast_one]
          rw [hc1, Complex.ofReal_one, one_mul, ReflectionWave.modulus]
        exact (norm_sub_le _ _).trans (by linarith [hu_bd, h1_bd, hSqrt_ge1])
      have hmu1_log := abel_direct_log_Ioc_complex le_rfl ht1 htM
        (fun n => ((c_mu1 n : ℝ) : ℂ) * phase ((n : ℝ) * α))
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hmu1_pref
      refine (norm_add_le _ _).trans ((add_le_add hmu1_log hmulog_bd).trans_eq (by ring))
    -- 3. `mixed U₀ U₀ * ζ`
    have hB3 : ‖∑ n ∈ Icc 1 t, (((mixed U₀ U₀ * ζ) n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
        Real.log (M : ℝ) * (Nat.log 2 M + 1 : ℝ) * Sqrt_I := by
      have hmix_eq : ∀ n ∈ Icc 1 t,
          (mixed U₀ U₀ * ζ) n = ∑ d ∈ Icc 1 (U₀ * U₀), if d ∣ n then mixed U₀ U₀ d else 0 := by
        intro n hn
        have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
        rw [coe_mul_zeta_apply]
        have h1 : (∑ d ∈ n.divisors, mixed U₀ U₀ d) =
            ∑ d ∈ n.divisors.filter (fun d => d ≤ U₀ * U₀), mixed U₀ U₀ d := by
          symm; apply sum_subset (filter_subset _ _)
          intro d _ hnot; rw [mem_filter] at hnot
          exact VaughanIdentity.mixed_support (not_le.mp fun hle => hnot ⟨by assumption, hle⟩)
        have hset : n.divisors.filter (fun d => d ≤ U₀ * U₀) =
            (Icc 1 (U₀ * U₀)).filter (fun d => d ∣ n) := by
          ext d; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn1, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, (show n ≠ 0 by omega)⟩, h.1.2⟩⟩
        rw [h1, hset, sum_filter]
      have hcongr : (∑ n ∈ Icc 1 t, (((mixed U₀ U₀ * ζ) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) =
          ∑ n ∈ Icc 1 t,
            (((∑ d ∈ Icc 1 (U₀ * U₀), if d ∣ n then mixed U₀ U₀ d else 0) : ℝ) : ℂ) *
              phase ((n : ℝ) * α) :=
        sum_congr rfl fun n hn => by rw [hmix_eq n hn]
      rw [hcongr, divisor_sum_phase_exchange]
      refine (minor_dyadic_divisor_phase_bound hM (Nat.mul_pos hU hU) hU2M htM hq hqQ hQM hDQ
        hcop happrox hlogM_nn (mixed U₀ U₀) fun d hd => ?_).trans ?_
      · obtain ⟨hd1, hdU2⟩ := mem_Icc.mp hd
        have hdM : d ≤ M := hdU2.trans hU2M
        unfold mixed
        rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (fun u v => smallMu U₀ u * smallLambda U₀ v)]
        have hper : ∀ u ∈ d.divisors, |smallMu U₀ u * smallLambda U₀ (d / u)| ≤ Real.log (M : ℝ) := by
          intro u hu
          have hu_dvd := (Nat.mem_divisors.mp hu).1
          have hu_pos := Nat.pos_of_mem_divisors hu
          have hq_pos : 1 ≤ d / u := Nat.div_pos (Nat.le_of_dvd hd1 hu_dvd) hu_pos
          have hq_le : d / u ≤ M := (Nat.div_le_self d u).trans hdM
          rw [abs_mul]
          have h1 : |smallMu U₀ u| ≤ 1 := by
            unfold smallMu; rw [VaughanIdentity.low_apply]
            split_ifs
            · simp only [ArithmeticFunction.intCoe_apply]
              exact_mod_cast (abs_moebius_le_one : |moebius u| ≤ 1)
            · rw [abs_zero]; exact zero_le_one
          have h2 : |smallLambda U₀ (d / u)| ≤ Real.log (M : ℝ) := by
            unfold smallLambda; rw [VaughanIdentity.low_apply]
            split_ifs
            · rw [abs_of_nonneg vonMangoldt_nonneg]
              exact vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le))
            · rw [abs_zero]; exact hlogM_nn
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hsum_d : |∑ u ∈ d.divisors, smallMu U₀ u * smallLambda U₀ (d / u)| ≤
            Real.log (M : ℝ) * tau d := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (Real.log (M : ℝ)) hper).trans_eq ?_
          rw [nsmul_eq_mul, tau, mul_comm]
        have htau_pow : tau d ≤ (tau d) ^ 5 := by
          have h1 : (1 : ℝ) ≤ tau d := by
            unfold tau
            exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          calc tau d = tau d * 1 ^ 4 := by ring
            _ ≤ tau d * (tau d) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1 4) (tau_nonneg d)
            _ = (tau d) ^ 5 := by ring
        exact hsum_d.trans (mul_le_mul_of_nonneg_left htau_pow hlogM_nn)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog2_U2 hlogM_nn) (Real.sqrt_nonneg _)
    -- 4. `longMu U₀ * longLambda U₀`
    have hB4 := minor_typeII_vonMangoldt_Icc_bound hM hU htM hq hqQ hQM hWU_Q hcop happrox (t := t)
    have htri : ‖(∑ n ∈ Icc 1 t, ((smallLambda U₀ n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 t, (((smallMu U₀ * ArithmeticFunction.log) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) -
        (∑ n ∈ Icc 1 t, (((mixed U₀ U₀ * ζ) n : ℝ) : ℂ) * phase ((n : ℝ) * α)) +
        (∑ n ∈ Icc 1 t, (((longMu U₀ * longLambda U₀) n : ℝ) : ℂ) * phase ((n : ℝ) * α))‖ ≤
        ‖∑ n ∈ Icc 1 t, ((smallLambda U₀ n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Icc 1 t, (((smallMu U₀ * ArithmeticFunction.log) n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Icc 1 t, (((mixed U₀ U₀ * ζ) n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ +
        ‖∑ n ∈ Icc 1 t, (((longMu U₀ * longLambda U₀) n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hnn_I : 0 ≤ Real.log (M : ℝ) * (Nat.log 2 M + 1 : ℝ) * Sqrt_I := by
      dsimp [Sqrt_I]; positivity
    dsimp only [Sqrt_I] at hB2 hB3 hnn_I
    linarith [htri, hB1, hB2, hB3, hB4, hnn_I]
  · have ht0 : t = 0 := by omega
    subst ht0
    simp only [Icc_eq_empty (by decide : ¬ 1 ≤ 0), sum_empty, norm_zero]
    positivity

/-- Exact 5-tuple LCM divisor representation for odd-restricted squarefree-sieved Type-I weights,
    with `|C_div d| ≤ 2 * B_ψ * τ(d)^5`. -/
theorem odd_sieved_divisor_representation
    {T Z₀ W D_max : ℕ} {B_ψ : ℝ}
    (_hT1 : 1 ≤ T) (_hZ1 : 1 ≤ Z₀) (_hW1 : 1 ≤ W)
    (hD_hi : 2 * W * (T * T) * (Z₀ ^ 2) ≤ D_max)
    (ρ₂ : ℕ → ℝ) (hρ_bd : ∀ u ∈ Icc 1 T, |ρ₂ u| ≤ 1)
    (ψ : ℕ → ℝ) (hB_ψ : 0 ≤ B_ψ)
    (hψ_bd : ∀ d₀ ∈ Icc 1 W, |ψ d₀| ≤ B_ψ * tau d₀) :
    ∃ C_div : ℕ → ℝ,
      (∀ d ∈ Icc 1 D_max, |C_div d| ≤ 2 * B_ψ * (tau d) ^ 5) ∧
      (∀ m : ℕ, 1 ≤ m →
        (if Odd m then (1 : ℝ) else 0) *
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ₂ m *
          (∑ d₀ ∈ Icc 1 W, if d₀ ∣ m then ψ d₀ else 0) =
        ∑ d ∈ Icc 1 D_max, if d ∣ m then C_div d else 0) := by
  let E_set : Finset ℕ := {1, 2}
  let sgnE (e : ℕ) : ℝ := if e = 1 then 1 else -1
  let Box5 := E_set ×ˢ (Icc 1 Z₀ ×ˢ (Icc 1 T ×ˢ (Icc 1 T ×ˢ Icc 1 W)))
  let lcm5 (w : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
    Nat.lcm w.1 (Nat.lcm w.2.2.2.2 (Nat.lcm (Nat.lcm w.2.2.1 w.2.2.2.1) (w.2.1 ^ 2)))
  let val5 (w : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
    sgnE w.1 * (moebius w.2.1 : ℝ) * ρ₂ w.2.2.1 * ρ₂ w.2.2.2.1 * ψ w.2.2.2.2
  have hlcm5_mem : ∀ w ∈ Box5, lcm5 w ∈ Icc 1 D_max := by
    rintro ⟨e, a₀, u₁, u₂, d₀⟩ hw
    obtain ⟨he, hw1⟩ := mem_product.mp hw
    obtain ⟨ha₀, hw2⟩ := mem_product.mp hw1
    obtain ⟨hu₁, hw3⟩ := mem_product.mp hw2
    obtain ⟨hu₂, hd₀⟩ := mem_product.mp hw3
    have he1 : 1 ≤ e ∧ e ≤ 2 := by
      simp only [E_set, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> omega
    obtain ⟨ha1, haZ⟩ := mem_Icc.mp ha₀
    obtain ⟨hu1_1, hu1_T⟩ := mem_Icc.mp hu₁
    obtain ⟨hu2_1, hu2_T⟩ := mem_Icc.mp hu₂
    obtain ⟨hd1, hdW⟩ := mem_Icc.mp hd₀
    have hpos : 1 ≤ lcm5 (e, a₀, u₁, u₂, d₀) :=
      Nat.lcm_pos he1.1 (Nat.lcm_pos hd1 (Nat.lcm_pos (Nat.lcm_pos hu1_1 hu2_1) (pow_pos ha1 2)))
    have hle_mul : ∀ x y : ℕ, Nat.lcm x y ≤ x * y := fun x y => Nat.div_le_self (x * y) _
    have hhi : lcm5 (e, a₀, u₁, u₂, d₀) ≤ D_max := by
      dsimp only [lcm5]
      calc Nat.lcm e (Nat.lcm d₀ (Nat.lcm (Nat.lcm u₁ u₂) (a₀ ^ 2)))
          ≤ e * Nat.lcm d₀ (Nat.lcm (Nat.lcm u₁ u₂) (a₀ ^ 2)) := hle_mul _ _
        _ ≤ e * (d₀ * Nat.lcm (Nat.lcm u₁ u₂) (a₀ ^ 2)) :=
            Nat.mul_le_mul_left e (hle_mul _ _)
        _ ≤ e * (d₀ * (Nat.lcm u₁ u₂ * (a₀ ^ 2))) :=
            Nat.mul_le_mul_left e (Nat.mul_le_mul_left d₀ (hle_mul _ _))
        _ ≤ e * (d₀ * ((u₁ * u₂) * (a₀ ^ 2))) :=
            Nat.mul_le_mul_left e (Nat.mul_le_mul_left d₀ (Nat.mul_le_mul_right (a₀ ^ 2) (hle_mul _ _)))
        _ = (e * d₀) * (u₁ * u₂) * (a₀ ^ 2) := by ring
        _ ≤ (2 * W) * (T * T) * (Z₀ ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul he1.2 hdW) (Nat.mul_le_mul hu1_T hu2_T))
              (Nat.pow_le_pow_left haZ 2)
        _ ≤ D_max := hD_hi
    exact mem_Icc.mpr ⟨hpos, hhi⟩
  let C_div (d : ℕ) : ℝ := ∑ w ∈ Box5.filter (fun w => lcm5 w = d), val5 w
  refine ⟨C_div, ?_, ?_⟩
  · intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hd_ne : d ≠ 0 := by omega
    let Sub_d := E_set ×ˢ (d.divisors ×ˢ (d.divisors ×ˢ (d.divisors ×ˢ d.divisors)))
    have hsub : Box5.filter (fun w => lcm5 w = d) ⊆ Sub_d := by
      rintro ⟨e, a₀, u₁, u₂, d₀⟩ hw
      obtain ⟨hwB, hlcm_eq⟩ := mem_filter.mp hw
      have he : e ∈ E_set := (mem_product.mp hwB).1
      dsimp only [lcm5] at hlcm_eq
      have hd_r : Nat.lcm d₀ (Nat.lcm (Nat.lcm u₁ u₂) (a₀ ^ 2)) ∣ d :=
        hlcm_eq ▸ Nat.dvd_lcm_right _ _
      have hd₀_d : d₀ ∣ d := dvd_trans (Nat.dvd_lcm_left _ _) hd_r
      have hd_r2 : Nat.lcm (Nat.lcm u₁ u₂) (a₀ ^ 2) ∣ d := dvd_trans (Nat.dvd_lcm_right _ _) hd_r
      have hd_u12 : Nat.lcm u₁ u₂ ∣ d := dvd_trans (Nat.dvd_lcm_left _ _) hd_r2
      have hu₁_d : u₁ ∣ d := dvd_trans (Nat.dvd_lcm_left _ _) hd_u12
      have hu₂_d : u₂ ∣ d := dvd_trans (Nat.dvd_lcm_right _ _) hd_u12
      have ha₀_d : a₀ ∣ d :=
        dvd_trans (dvd_pow_self a₀ two_ne_zero) (dvd_trans (Nat.dvd_lcm_right _ _) hd_r2)
      exact mem_product.mpr ⟨he, mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha₀_d, hd_ne⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu₁_d, hd_ne⟩,
          mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu₂_d, hd_ne⟩,
            Nat.mem_divisors.mpr ⟨hd₀_d, hd_ne⟩⟩⟩⟩⟩
    have hval_le : ∀ w ∈ Box5.filter (fun w => lcm5 w = d), |val5 w| ≤ B_ψ * tau d := by
      rintro ⟨e, a₀, u₁, u₂, d₀⟩ hw
      obtain ⟨hwB, hlcm_eq⟩ := mem_filter.mp hw
      obtain ⟨he, hw1⟩ := mem_product.mp hwB
      obtain ⟨_, hw2⟩ := mem_product.mp hw1
      obtain ⟨hu₁, hw3⟩ := mem_product.mp hw2
      obtain ⟨hu₂, hd₀⟩ := mem_product.mp hw3
      have hsgn : |sgnE e| ≤ 1 := by dsimp [sgnE]; split_ifs <;> norm_num
      have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h1 := hρ_bd u₁ hu₁
      have h2 := hρ_bd u₂ hu₂
      have hd₀_d : d₀ ∣ d := by
        dsimp only [lcm5] at hlcm_eq
        exact dvd_trans (Nat.dvd_lcm_left _ _) (hlcm_eq ▸ Nat.dvd_lcm_right _ _)
      have htau_le : tau d₀ ≤ tau d := by
        unfold tau
        exact_mod_cast card_le_card fun x hx =>
          Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hx).1 hd₀_d, hd_ne⟩
      have hψ := (hψ_bd d₀ hd₀).trans (mul_le_mul_of_nonneg_left htau_le hB_ψ)
      dsimp only [val5]
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have hprod1 : |sgnE e| * |(moebius a₀ : ℝ)| * |ρ₂ u₁| * |ρ₂ u₂| ≤ 1 := by
        have ha : |sgnE e| * |(moebius a₀ : ℝ)| ≤ 1 :=
          (mul_le_mul hsgn hmu (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hb : |sgnE e| * |(moebius a₀ : ℝ)| * |ρ₂ u₁| ≤ 1 :=
          (mul_le_mul ha h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul hb h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul hprod1 hψ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    dsimp [C_div]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (B_ψ * tau d) hval_le).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((Box5.filter (fun w => lcm5 w = d)).card : ℝ) ≤ 2 * (tau d) ^ 4 := by
      have hc1 : (Box5.filter (fun w => lcm5 w = d)).card ≤ Sub_d.card := card_le_card hsub
      have hc2 : (Sub_d.card : ℝ) = 2 * (tau d) ^ 4 := by
        dsimp [Sub_d, E_set]
        simp only [card_product, Nat.cast_mul]
        have hE_card : (({1, 2} : Finset ℕ).card : ℝ) = 2 := by
          rw [card_pair (by decide : 1 ≠ 2)]; norm_num
        rw [hE_card]; unfold tau; ring
      exact (by exact_mod_cast hc1 : ((Box5.filter _).card : ℝ) ≤ (Sub_d.card : ℝ)).trans_eq hc2
    calc ((Box5.filter (fun w => lcm5 w = d)).card : ℝ) * (B_ψ * tau d)
        ≤ (2 * (tau d) ^ 4) * (B_ψ * tau d) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hB_ψ (tau_nonneg d))
      _ = 2 * B_ψ * (tau d) ^ 5 := by ring
  · intro m hm1
    have hodd_eq : (if Odd m then (1 : ℝ) else 0) =
        ∑ e ∈ E_set, if e ∣ m then sgnE e else 0 := by
      dsimp [E_set, sgnE]
      rw [sum_insert (by decide), sum_singleton, if_pos (one_dvd m), if_pos rfl]
      by_cases h2 : 2 ∣ m
      · have hno : ¬ Odd m := by
          rw [Nat.odd_iff]; have := Nat.mod_eq_zero_of_dvd h2; omega
        rw [if_neg hno, if_pos h2, if_neg (by decide : ¬ 2 = 1)]
        ring
      · have hod : Odd m := by
          rw [Nat.odd_iff]
          exact (Nat.mod_two_eq_zero_or_one m).resolve_left fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
        rw [if_pos hod, if_neg h2, add_zero]
    have hpres_eq : boundedSqPresieve T ρ₂ m =
        (∑ u₁ ∈ Icc 1 T, if u₁ ∣ m then ρ₂ u₁ else 0) *
        (∑ u₂ ∈ Icc 1 T, if u₂ ∣ m then ρ₂ u₂ else 0) := by
      unfold boundedSqPresieve
      have hset : m.divisors.filter (fun u => u ≤ T) = (Icc 1 T).filter (fun u => u ∣ m) := by
        ext u; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm1, h.2⟩, h.1.1⟩,
               fun h => ⟨⟨h.2, (show m ≠ 0 by omega)⟩, h.1.2⟩⟩
      rw [hset, sum_filter, sq]
    rw [hodd_eq, hpres_eq]
    have hsum_prod : ∀ {α₁ β₁ : Type} (s₁ : Finset α₁) (t₁ : Finset β₁) (f₁ : α₁ → ℝ) (g₁ : β₁ → ℝ),
        (∑ x ∈ s₁, f₁ x) * (∑ y ∈ t₁, g₁ y) = ∑ p ∈ s₁ ×ˢ t₁, f₁ p.1 * g₁ p.2 :=
      fun s₁ t₁ f₁ g₁ => by rw [sum_product, sum_mul]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
    have hbox_sum :
        (∑ e ∈ E_set, if e ∣ m then sgnE e else 0) *
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) *
          ((∑ u₁ ∈ Icc 1 T, if u₁ ∣ m then ρ₂ u₁ else 0) *
            (∑ u₂ ∈ Icc 1 T, if u₂ ∣ m then ρ₂ u₂ else 0)) *
          (∑ d₀ ∈ Icc 1 W, if d₀ ∣ m then ψ d₀ else 0) =
        ∑ w ∈ Box5, if lcm5 w ∣ m then val5 w else 0 := by
      rw [show ∀ A B C D E : ℝ, A * B * (C * D) * E = A * (B * (C * (D * E))) from
        fun _ _ _ _ _ => by ring]
      rw [hsum_prod (Icc 1 T) (Icc 1 W),
        hsum_prod (Icc 1 T) (Icc 1 T ×ˢ Icc 1 W),
        hsum_prod (Icc 1 Z₀) (Icc 1 T ×ˢ Icc 1 T ×ˢ Icc 1 W),
        hsum_prod E_set (Icc 1 Z₀ ×ˢ Icc 1 T ×ˢ Icc 1 T ×ˢ Icc 1 W)]
      dsimp only [Box5, lcm5, val5]
      refine sum_congr rfl fun w _ => ?_
      rcases w with ⟨e, a₀, u₁, u₂, d₀⟩
      dsimp only
      simp only [Nat.lcm_dvd_iff]
      by_cases he : e ∣ m <;> by_cases ha : a₀ ^ 2 ∣ m <;>
        by_cases hu1 : u₁ ∣ m <;> by_cases hu2 : u₂ ∣ m <;> by_cases hd : d₀ ∣ m <;>
        (simp [he, ha, hu1, hu2, hd]; try ring)
    rw [hbox_sum, ← Finset.sum_fiberwise_of_maps_to hlcm5_mem]
    refine sum_congr rfl fun d _ => ?_
    dsimp [C_div]
    by_cases hdm : d ∣ m
    · rw [if_pos hdm]
      refine sum_congr rfl fun w hw => if_pos ((mem_filter.mp hw).2 ▸ hdm)
    · rw [if_neg hdm]
      exact sum_eq_zero fun w hw => if_neg ((mem_filter.mp hw).2.symm ▸ hdm)

/-- Pointwise `2 * B_ρ^2 * (log X)^2 * τ(m)^4` envelope for `boundedSqPresieve T ρ' m * (-low m Y' + muTypeI U' V' m * (log g + log m))`. -/
theorem presieved_typeI_rest_abs_le
    {X T U' V' Y' g m : ℕ} {B_ρ : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ))
    (hY'X : Y' ≤ X) (hg1 : 1 ≤ g) (hgX : g ≤ X)
    (hm1 : 1 ≤ m) (hmX : m ≤ X)
    (ρ' : ℕ → ℝ) (hB_ρ : 0 ≤ B_ρ)
    (hρ'_bd : ∀ u ∈ Icc 1 T, |ρ' u| ≤ B_ρ) :
    |boundedSqPresieve T ρ' m *
      (-WeightedPan.low m Y' + muTypeI U' V' m * (Real.log (g : ℝ) + Real.log (m : ℝ)))| ≤
      3 * B_ρ ^ 2 * (Real.log (X : ℝ)) ^ 2 * (tau m) ^ 4 := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hm_ne : m ≠ 0 := by omega
  have hW_bd : |boundedSqPresieve T ρ' m| ≤ B_ρ ^ 2 * (tau m) ^ 2 := by
    unfold boundedSqPresieve
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ' u| ≤ B_ρ * tau m := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ B_ρ fun u hu => ?_).trans ?_
      · obtain ⟨hd, huT⟩ := mem_filter.mp hu
        exact hρ'_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, huT⟩)
      · rw [nsmul_eq_mul, mul_comm, tau]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _)) hB_ρ
    rw [← mul_pow, ← sq_abs (∑ u ∈ _, ρ' u)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hlow_bd : |WeightedPan.low m Y'| ≤ (tau m) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
    unfold WeightedPan.low
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ)) fun d₀ hd₀ => ?_).trans ?_
    · obtain ⟨hdI, _⟩ := mem_filter.mp hd₀
      obtain ⟨hd2, hdY⟩ := mem_Icc.mp hdI
      exact BadModulus.weight_bound (by omega) (hdY.trans hY'X)
    · rw [nsmul_eq_mul]
      have hcard_le : (((Icc 2 Y').filter (fun d₀ => d₀ ∣ m)).card : ℝ) ≤ tau m := by
        unfold tau
        exact_mod_cast card_le_card fun d₀ hd₀ =>
          Nat.mem_divisors.mpr ⟨(mem_filter.mp hd₀).2, hm_ne⟩
      have htau1 : (1 : ℝ) ≤ tau m := by
        unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm_ne⟩
      have htm2 : tau m ≤ (tau m) ^ 2 := by nlinarith
      have hL2 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      exact mul_le_mul (hcard_le.trans htm2) hL2 hlogX_pos.le (sq_nonneg _)
  have hmuI_bd : |muTypeI U' V' m| ≤ (tau m) ^ 2 := by
    rw [muTypeI_eq_neg_rect_sum U' V' hm1, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun w _ => ?_).trans ?_
    · rw [abs_mul]
      have h1 : |(moebius w.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 : |(moebius w.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [nsmul_eq_mul, mul_one]
      have hsub : (Icc 1 U' ×ˢ Icc 1 V').filter (fun w => w.1 * w.2 ∣ m) ⊆
          m.divisors ×ˢ m.divisors := fun w hw => by
        have hdvd := (mem_filter.mp hw).2
        exact mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right w.1 w.2) hdvd, hm_ne⟩,
           Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left w.2 w.1) hdvd, hm_ne⟩⟩
      have hc : (((Icc 1 U' ×ˢ Icc 1 V').filter (fun w => w.1 * w.2 ∣ m)).card : ℝ) ≤
          ((m.divisors ×ˢ m.divisors).card : ℝ) := by exact_mod_cast card_le_card hsub
      simpa only [card_product, Nat.cast_mul, tau, sq] using hc
  have hlog_gm : |Real.log (g : ℝ) + Real.log (m : ℝ)| ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by
    have hlg0 : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg1)
    have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hlg : Real.log (g : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hg1) (by exact_mod_cast hgX)
    have hlm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX)
    rw [abs_of_nonneg (add_nonneg hlg0 hlm0)]
    nlinarith [hl]
  have hsum_bd : |-WeightedPan.low m Y' + muTypeI U' V' m * (Real.log (g : ℝ) + Real.log (m : ℝ))| ≤
      3 * (tau m) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h2 : |muTypeI U' V' m| * |Real.log (g : ℝ) + Real.log (m : ℝ)| ≤
        (tau m) ^ 2 * (2 * (Real.log (X : ℝ)) ^ 2) :=
      mul_le_mul hmuI_bd hlog_gm (abs_nonneg _) (sq_nonneg _)
    linarith
  rw [abs_mul]
  calc |boundedSqPresieve T ρ' m| * _
      ≤ (B_ρ ^ 2 * (tau m) ^ 2) * (3 * (tau m) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
        mul_le_mul hW_bd hsum_bd (abs_nonneg _) (mul_nonneg (sq_nonneg B_ρ) (sq_nonneg _))
    _ = 3 * B_ρ ^ 2 * (Real.log (X : ℝ)) ^ 2 * (tau m) ^ 4 := by ring

/-- Major-arc rational exponential-sum bound on `(Ioc Y t).filter (fun m => Odd m ∧ Squarefree m)`
    with exact zero main term across all reduced and non-reduced odd residue classes mod `2q`. -/
theorem major_rational_odd_presieved_ioc_bound
    {X₀ M_top T U V Y Z₀ q t : ℕ} {a : ℤ} {ε_log ε_plain : ℝ}
    (hx1 : 1 ≤ X₀) (hl0 : 1 ≤ Real.log (X₀ : ℝ))
    (hM_ge_X : X₀ ≤ M_top) (hM_le_3X : M_top ≤ 3 * X₀)
    (hl3 : Real.log ((3 * X₀ : ℕ) : ℝ) ≤ 2 * Real.log (X₀ : ℝ))
    (hq1 : 1 ≤ q) (h2q_lt_T : 2 * q < T) (hT_le_Y : T ≤ Y)
    (hZ1 : 1 ≤ Z₀) (hZX : Z₀ ≤ X₀) (hTTZ_X : T * T * Z₀ ≤ X₀)
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV_Y : U * V ≤ Y) (hYX : Y ≤ X₀)
    (h2q_YTZ : 2 * q ≤ Y / (T * T * Z₀))
    (hYt : Y < t) (htM : t ≤ M_top)
    (ρ₂ : ℕ → ℝ) (hρ1 : ρ₂ 1 = 1)
    (hρ_sf : ∀ u, ¬ Squarefree u → ρ₂ u = 0)
    (hρ_bd : ∀ u ∈ Icc 1 T, |ρ₂ u| ≤ 1)
    (hε_log : 0 ≤ ε_log) (hε_plain : 0 ≤ ε_plain)
    (hlogI_q : ∀ g₁ ∈ Icc 1 (2 * q),
      |logInv (2 * q) (Y / g₁) - ((2 * q : ℕ) : ℝ) / ((2 * q).totient : ℝ)| ≤ ε_log)
    (hplain_Y_q : ∀ g₁ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 2 (T * T * Z₀),
      ∀ u ∈ Icc ((Y / g₁) / R) (Y / g₁), |plainInv (R * (2 * q)) u| ≤ ε_plain)
    (hplain_divY_q : ∀ g₁ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 1 (T * T * Z₀),
      ∀ R₁ ∈ R.divisors, |plainInv (R * (2 * q)) ((Y / g₁) / R₁)| ≤ ε_plain)
    (hplain_divV_q : ∀ z₂ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 1 (T * T * Z₀),
      ∀ R₂ ∈ R.divisors, |plainInv (R * (2 * q)) ((V / z₂) / R₂)| ≤ ε_plain) :
    ‖∑ m ∈ (Ioc Y t).filter (fun m => Odd m ∧ Squarefree m),
      ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) *
        phase ((m : ℝ) * ((a : ℝ) / q))‖ ≤
      ((2 * q : ℕ) : ℝ) ^ 6 * (
        2 * BVCharacter.family M_top (2 * q) +
        (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) +
        10 * (2 : ℝ) ^ 272 * (((3 * X₀ : ℕ) : ℝ) / (Z₀ : ℝ)) * (Real.log ((3 * X₀ : ℕ) : ℝ)) ^ 274 +
        ((3 * X₀ : ℕ) : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log ((3 * X₀ : ℕ) : ℝ)) ^ 22) +
        250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log ((3 * X₀ : ℕ) : ℝ)) ^ 8) := by
  let M2 : ℕ := 2 * q
  have hM2_pos : 0 < M2 := by dsimp [M2]; omega
  have hM2_1 : 1 ≤ M2 := hM2_pos
  have hT1 : 1 ≤ T := by omega
  let X3 : ℕ := 3 * X₀
  have hX0_X3 : X₀ ≤ X3 := by dsimp [X3]; omega
  have hl_X3 : 1 ≤ Real.log (X3 : ℝ) :=
    hl0.trans (Real.log_le_log (by exact_mod_cast hx1) (by exact_mod_cast hX0_X3))
  have hl_Mtop : 1 ≤ Real.log (M_top : ℝ) :=
    hl0.trans (Real.log_le_log (by exact_mod_cast hx1) (by exact_mod_cast hM_ge_X))
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_Y
  -- Partition `(Ioc Y t).filter (fun m => Odd m ∧ Squarefree m)` by `c = m % M2 ∈ (range M2).filter Odd`
  have hmaps_c : ∀ m ∈ (Ioc Y t).filter (fun m => Odd m ∧ Squarefree m),
      m % M2 ∈ (range M2).filter Odd := by
    intro m hm
    obtain ⟨_, hodd, _⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m hM2_pos), ?_⟩
    rw [Nat.odd_iff] at hodd ⊢
    have hmod2 : (m % M2) % 2 = m % 2 := Nat.mod_mod_of_dvd m (dvd_mul_right 2 q)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_c]
  let E_unit : ℝ :=
    2 * BVCharacter.family M_top M2 +
    (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) +
    10 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 +
    (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
    250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8
  have hE_unit_nn : 0 ≤ E_unit := by
    dsimp [E_unit]
    have hf_nn : 0 ≤ BVCharacter.family M_top M2 := BVCharacter.family_nonneg M_top M2
    positivity
  let B_cls : ℝ := ((M2 : ℕ) : ℝ) ^ 5 * E_unit
  have hB_cls_nn : 0 ≤ B_cls := mul_nonneg (pow_nonneg (Nat.cast_nonneg M2) 5) hE_unit_nn
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B_cls ?_).trans ?_)
  · intro c hc
    obtain ⟨hc_rng, hc_odd⟩ := mem_filter.mp hc
    have hc_lt : c < M2 := mem_range.mp hc_rng
    -- Factor out the constant rational phase `phase ((c : ℝ) * ((a : ℝ) / q))`
    have hphase_c : ∀ m ∈ ((Ioc Y t).filter (fun m => Odd m ∧ Squarefree m)).filter (fun m => m % M2 = c),
        ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) * phase ((m : ℝ) * ((a : ℝ) / q)) =
        phase ((c : ℝ) * ((a : ℝ) / q)) * ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) := by
      intro m hm
      have hmc : m % M2 = c := (mem_filter.mp hm).2
      obtain ⟨k_div, hk_div⟩ : ∃ k_div : ℕ, (2 * q) * k_div + c = m :=
        ⟨m / M2, by dsimp [M2]; rw [← hmc]; exact Nat.div_add_mod m (2 * q)⟩
      have harg : (m : ℝ) * ((a : ℝ) / q) =
          (c : ℝ) * ((a : ℝ) / q) + (((2 * (k_div : ℤ) * a) : ℤ) : ℝ) := by
        have hmR : (m : ℝ) = 2 * (q : ℝ) * (k_div : ℝ) + (c : ℝ) := by
          exact_mod_cast hk_div.symm
        have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        rw [hmR]; push_cast; field_simp [hqR_ne]; ring
      rw [harg, phase_add_int, mul_comm]
    have hset_c : ((Ioc Y t).filter (fun m => Odd m ∧ Squarefree m)).filter (fun m => m % M2 = c) =
        (Ioc Y t).filter (fun m => Nat.ModEq M2 m c ∧ Squarefree m) := by
      ext m; simp only [mem_filter]
      constructor
      · rintro ⟨⟨hIo, _, hsf⟩, hmc⟩
        exact ⟨hIo, by change m % M2 = c % M2; rw [hmc, Nat.mod_eq_of_lt hc_lt], hsf⟩
      · rintro ⟨hIo, hmod, hsf⟩
        have hmc : m % M2 = c := by
          have h1 : m % M2 = c % M2 := hmod
          rwa [Nat.mod_eq_of_lt hc_lt] at h1
        have hm_odd : Odd m := by
          rw [Nat.odd_iff] at hc_odd ⊢
          have hmod2 : (m % M2) % 2 = m % 2 := Nat.mod_mod_of_dvd m (dvd_mul_right 2 q)
          omega
        exact ⟨⟨hIo, hm_odd, hsf⟩, hmc⟩
    rw [sum_congr rfl hphase_c, ← mul_sum, norm_mul, ReflectionWave.modulus, one_mul, hset_c,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    let g : ℕ := Nat.gcd c M2
    have hg_c : g ∣ c := Nat.gcd_dvd_left c M2
    have hg_M2 : g ∣ M2 := Nat.gcd_dvd_right c M2
    have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_M2 hM2_pos
    have hg_le_M2 : g ≤ M2 := Nat.le_of_dvd hM2_pos hg_M2
    by_cases hsfg : Squarefree g
    · rcases eq_or_lt_of_le hg1 with hg_eq1 | hg2
      · -- Case 1: `g = 1`, i.e., `Nat.Coprime c M2`
        have hcop_c : Nat.Coprime c M2 := Nat.coprime_iff_gcd_eq_one.mpr hg_eq1.symm
        let P_c := (Ioc Y t).filter (fun m => Nat.ModEq M2 m c)
        -- Split `K_UVY U V Y m = vonMangoldt m - low m Y + muTypeI U V m * log m` on `Y < m`
        have hK_split : (∑ m ∈ (Ioc Y t).filter (fun m => Nat.ModEq M2 m c ∧ Squarefree m),
            boundedSqPresieve T ρ₂ m * K_UVY U V Y m) =
            (∑ m ∈ P_c.filter Squarefree, boundedSqPresieve T ρ₂ m * vonMangoldt m) +
            (∑ m ∈ P_c,
              (boundedSqPresieve T ρ₂ m * (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
                (if Squarefree m then (1 : ℝ) else 0)) := by
          have hff : (Ioc Y t).filter (fun m => Nat.ModEq M2 m c ∧ Squarefree m) = P_c.filter Squarefree := by
            ext m; simp only [P_c, mem_filter, and_assoc]
          rw [hff]
          simp only [sum_filter (s := P_c)]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun m hm => ?_
          by_cases hsf : Squarefree m
          · have hYm : Y < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
            simp only [if_pos hsf, mul_one]
            rw [K_UVY_gt_Y_eq hU_le_Y hV_le_Y hYm]; ring
          · simp only [if_neg hsf, mul_zero, add_zero]
        rw [hK_split]
        -- 1a. `vonMangoldt` on `P_c.filter Squarefree` equals `prefixSum c M2 t - prefixSum c M2 Y`
        --     minus non-squarefree prime powers in `P_c`
        have hW1_on_prime : ∀ m ∈ P_c.filter Squarefree,
            boundedSqPresieve T ρ₂ m * vonMangoldt m = vonMangoldt m := by
          intro m hm
          obtain ⟨hmP, hsf⟩ := mem_filter.mp hm
          have hYm : Y < m := (mem_Ioc.mp (mem_filter.mp hmP).1).1
          by_cases hp : m.Prime
          · have hTm : T < m := lt_of_le_of_lt hT_le_Y hYm
            have hdiv1 : m.divisors.filter (fun u => u ≤ T) = {1} := by
              ext u; simp only [mem_filter, Nat.mem_divisors, mem_singleton]
              constructor
              · rintro ⟨⟨hdvd, _⟩, huT⟩
                rcases hp.eq_one_or_self_of_dvd u hdvd with rfl | rfl
                · rfl
                · omega
              · rintro rfl; exact ⟨⟨one_dvd m, hp.ne_zero⟩, hT1⟩
            unfold boundedSqPresieve
            rw [hdiv1, sum_singleton, hρ1, one_pow, one_mul]
          · have hnpp : ¬ IsPrimePow m := fun hpp =>
              hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf, hpp⟩)
            rw [vonMangoldt_eq_zero_iff.mpr hnpp, mul_zero]
        rw [sum_congr rfl hW1_on_prime]
        have hpref_diff : ProgressionBridge.prefixSum c M2 t - ProgressionBridge.prefixSum c M2 Y =
            (∑ m ∈ P_c.filter Squarefree, vonMangoldt m) +
            (∑ m ∈ P_c.filter (fun m => ¬ Squarefree m), vonMangoldt m) := by
          have h1 : ProgressionBridge.prefixSum c M2 t - ProgressionBridge.prefixSum c M2 Y = ∑ m ∈ P_c, vonMangoldt m := by
            unfold ProgressionBridge.prefixSum
            have hI : Icc 1 t = Icc 1 Y ∪ Ioc Y t := by
              ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
            have hdisj : Disjoint (Icc 1 Y) (Ioc Y t) := by
              rw [disjoint_left]; intro m h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
            simp only [sum_filter]
            rw [hI, sum_union hdisj, add_sub_cancel_left]
            dsimp [P_c]; rw [sum_filter]
          rw [h1, ← sum_filter_add_sum_filter_not P_c Squarefree]
        have hnotsf_bd : |∑ m ∈ P_c.filter (fun m => ¬ Squarefree m), vonMangoldt m| ≤
            (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) := by
          rw [abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
          have hsub_pp : P_c.filter (fun m => ¬ Squarefree m) ⊆
              (Icc 1 M_top).filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m M_top)) := by
            intro m hm
            obtain ⟨hmP, hnsf⟩ := mem_filter.mp hm
            obtain ⟨hYm, hmt⟩ := mem_Ioc.mp (mem_filter.mp hmP).1
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hmt.trans htM⟩, fun h => hnsf h.1⟩
          exact (sum_le_sum_of_subset_of_nonneg hsub_pp (fun _ _ _ => vonMangoldt_nonneg)).trans
            (proper_prime_powers_and_factors_sum_le (by omega) hl_Mtop)
        have hbv_est : |(prefixSum c M2 t - prefixSum c M2 Y) -
            (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))| ≤ 2 * BVCharacter.family M_top M2 := by
          have he1 := BVCharacter.estimate hM2_pos hcop_c.symm htM
          have he2 := BVCharacter.estimate hM2_pos hcop_c.symm (hYt.le.trans htM)
          have hlf : LevelHalf.localFactor c M2 = ((M2.totient : ℝ))⁻¹ := by
            unfold LevelHalf.localFactor; rw [if_pos hcop_c.symm]
          rw [hlf] at he1 he2
          have hsub_cast : ((t : ℝ) - (Y : ℝ)) * ((M2.totient : ℝ))⁻¹ =
              ((t - Y : ℕ) : ℝ) / (M2.totient : ℝ) := by
            rw [Nat.cast_sub hYt.le, div_eq_mul_inv]
          have htri1 := abs_sub_le (prefixSum c M2 t - prefixSum c M2 Y)
            ((t : ℝ) * (M2.totient : ℝ)⁻¹ - (Y : ℝ) * (M2.totient : ℝ)⁻¹)
            (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))
          rw [show (t : ℝ) * (M2.totient : ℝ)⁻¹ - (Y : ℝ) * (M2.totient : ℝ)⁻¹ =
              ((t : ℝ) - (Y : ℝ)) * (M2.totient : ℝ)⁻¹ by ring, hsub_cast, sub_self, abs_zero, add_zero] at htri1
          rw [abs_le] at he1 he2 ⊢
          constructor <;> linarith
        -- 1b. Replace `Squarefree m` on `P_c` by `sqZ m` via `fiber_high_sqfactor_tail`
        let sqZ (m : ℕ) : ℝ := ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0
        let F_rest (m : ℕ) : ℝ :=
          boundedSqPresieve T ρ₂ m * (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))
        have hPc_sub : P_c ⊆ Icc 1 X3 := fun m hm => by
          obtain ⟨hYm, hmt⟩ := mem_Ioc.mp (mem_filter.mp hm).1
          exact mem_Icc.mpr ⟨by omega, (hmt.trans htM).trans hM_le_3X⟩
        have hF_rest_bd : ∀ m ∈ P_c, |F_rest m| ≤ 3 * (Real.log (X3 : ℝ)) ^ 2 * (tau m) ^ 4 := by
          intro m hm
          obtain ⟨hm1, hmX3⟩ := mem_Icc.mp (hPc_sub hm)
          have hb := presieved_typeI_rest_abs_le (T := T) (U' := U) (V' := V) (Y' := Y) (g := 1)
            hl_X3 (hYX.trans hX0_X3) le_rfl (by dsimp [X3]; omega) hm1 hmX3 ρ₂ zero_le_one hρ_bd
          simpa only [F_rest, Nat.cast_one, Real.log_one, zero_add, one_pow, mul_one] using hb
        have htail_g1 : |(∑ m ∈ P_c, F_rest m * (if Squarefree m then (1 : ℝ) else 0)) -
            (∑ m ∈ P_c, F_rest m * sqZ m)| ≤
            3 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 := by
          rw [← sum_sub_distrib]
          simpa only [← mul_sub] using
            fiber_high_sqfactor_tail hl_X3 hZ1 (hZX.trans hX0_X3) le_rfl (by norm_num : (0 : ℝ) ≤ 3)
              P_c hPc_sub F_rest hF_rest_bd
        -- 1c. Evaluate `∑ m ∈ P_c, F_rest m * sqZ m` via `reduced_class_sieved_low_approx`
        --     and `reduced_class_sieved_muTypeI_bound`
        have hsiev_split_g1 : (∑ m ∈ P_c, F_rest m * sqZ m) =
            -(∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * WeightedPan.low m Y) +
            (∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * muTypeI U V m *
              (Real.log ((1 : ℕ) : ℝ) + Real.log (m : ℝ))) := by
          dsimp [F_rest]
          rw [← sum_neg_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun m _ => ?_
          rw [Nat.cast_one, Real.log_one, zero_add]; ring
        have hY_div1_TZ : 1 ≤ Y / (T * T * Z₀) := by
          have : 2 ≤ Y / (T * T * Z₀) := (show 2 ≤ 2 * q by omega).trans h2q_YTZ
          omega
        have hlow_g1 := reduced_class_sieved_low_approx (X := X3) (M := M2) (b := c)
          (T := T) (Z₀ := Z₀) (W := Y) (Y' := Y) (s' := t)
          (B_ρ := 1) (ε_log := ε_log) (ε_plain := ε_plain)
          hl_X3 hM2_1 hcop_c hT1 hZ1 (hTTZ_X.trans hX0_X3) (hYX.trans hX0_X3) hY_div1_TZ hYt.le
          ρ₂ zero_le_one hρ_sf hρ_bd hε_log hε_plain
          (by simpa only [Nat.div_one] using hlogI_q 1 (mem_Icc.mpr ⟨le_rfl, hM2_1⟩))
          (fun R hR u hu =>
            hplain_Y_q 1 (mem_Icc.mpr ⟨le_rfl, hM2_1⟩) R hR u (by simpa only [Nat.div_one] using hu))
        have hY1 : 1 ≤ Y := le_trans hT1 hT_le_Y
        have hmuI_g1 := reduced_class_sieved_muTypeI_bound (X := X3) (M := M2) (b := c)
          (T := T) (U' := U) (V' := V) (Y := Y) (Z₀ := Z₀) (g := 1) (Y' := Y) (s' := t)
          (B_ρ := 1) (ε_plain := ε_plain)
          hl_X3 hM2_1 hcop_c hT1 hZ1 (hTTZ_X.trans hX0_X3)
          (hU_le_Y.trans (hYX.trans hX0_X3)) (hV_le_Y.trans (hYX.trans hX0_X3))
          (hYX.trans hX0_X3) hUV_Y le_rfl (by dsimp [X3]; omega)
          hY1 hYt.le (htM.trans hM_le_3X)
          ρ₂ zero_le_one hρ_sf hρ_bd hε_plain
          (fun R hR R₂ hR₂ => by
            simpa only [Nat.div_one] using hplain_divV_q 1 (mem_Icc.mpr ⟨le_rfl, hM2_1⟩) R hR R₂ hR₂)
        simp only [hρ1, one_pow, one_mul, mul_one] at hlow_g1 hmuI_g1
        -- Notice exact class-by-class cancellation `((t - Y) / φ(2q)) - ((t - Y) / φ(2q)) = 0`
        have hdens_le : (((t - Y : ℕ) : ℝ) / (M2 : ℝ)) ≤ (X3 : ℝ) := by
          have htX3 : ((t - Y : ℕ) : ℝ) ≤ (X3 : ℝ) := by
            exact_mod_cast (Nat.sub_le t Y).trans (htM.trans hM_le_3X)
          exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hM2_1)).trans htX3
        have hM2_pow5 : (1 : ℝ) ≤ ((M2 : ℕ) : ℝ) ^ 5 :=
          one_le_pow₀ (by exact_mod_cast hM2_1)
        have hL_ge1 : (1 : ℝ) ≤ Real.log (X3 : ℝ) := hl_X3
        have hL11_22 : (Real.log (X3 : ℝ)) ^ 11 ≤ (Real.log (X3 : ℝ)) ^ 22 :=
          pow_le_pow_right₀ hL_ge1 (by decide)
        have hL5_8 : (Real.log (X3 : ℝ)) ^ 5 ≤ (Real.log (X3 : ℝ)) ^ 8 :=
          pow_le_pow_right₀ hL_ge1 (by decide)
        have hL7_8 : (Real.log (X3 : ℝ)) ^ 7 ≤ (Real.log (X3 : ℝ)) ^ 8 :=
          pow_le_pow_right₀ hL_ge1 (by decide)
        have htotal_g1 : |(∑ m ∈ P_c.filter Squarefree, vonMangoldt m) +
            ∑ m ∈ P_c, F_rest m * (if Squarefree m then (1 : ℝ) else 0)| ≤ E_unit := by
          have hid : (∑ m ∈ P_c.filter Squarefree, vonMangoldt m) +
              (∑ m ∈ P_c, F_rest m * (if Squarefree m then (1 : ℝ) else 0)) =
              ((prefixSum c M2 t - prefixSum c M2 Y) - (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))) -
              (∑ m ∈ P_c.filter (fun m => ¬ Squarefree m), vonMangoldt m) +
              ((∑ m ∈ P_c, F_rest m * (if Squarefree m then (1 : ℝ) else 0)) -
                (∑ m ∈ P_c, F_rest m * sqZ m)) -
              ((∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * WeightedPan.low m Y) -
                (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))) +
              (∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * muTypeI U V m *
                (Real.log ((1 : ℕ) : ℝ) + Real.log (m : ℝ))) := by
            rw [hsiev_split_g1]; linarith [hpref_diff]
          rw [hid]
          have htri_all :
              |((prefixSum c M2 t - prefixSum c M2 Y) - (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))) -
                (∑ m ∈ P_c.filter (fun m => ¬ Squarefree m), vonMangoldt m) +
                ((∑ m ∈ P_c, F_rest m * (if Squarefree m then (1 : ℝ) else 0)) -
                  (∑ m ∈ P_c, F_rest m * sqZ m)) -
                ((∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * WeightedPan.low m Y) -
                  (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))) +
                (∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * muTypeI U V m *
                  (Real.log ((1 : ℕ) : ℝ) + Real.log (m : ℝ)))| ≤
              |(prefixSum c M2 t - prefixSum c M2 Y) - (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))| +
              |∑ m ∈ P_c.filter (fun m => ¬ Squarefree m), vonMangoldt m| +
              |(∑ m ∈ P_c, F_rest m * (if Squarefree m then (1 : ℝ) else 0)) -
                (∑ m ∈ P_c, F_rest m * sqZ m)| +
              |(∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * WeightedPan.low m Y) -
                (((t - Y : ℕ) : ℝ) / (M2.totient : ℝ))| +
              |∑ m ∈ P_c, sqZ m * boundedSqPresieve T ρ₂ m * muTypeI U V m *
                (Real.log ((1 : ℕ) : ℝ) + Real.log (m : ℝ))| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
          refine htri_all.trans ?_
          have h1_low : (((t - Y : ℕ) : ℝ) / (M2 : ℝ)) *
              (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X3 : ℝ)) ^ 11) ≤
              (X3 : ℝ) * (ε_log + 3 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) := by
            refine mul_le_mul hdens_le (add_le_add le_rfl ?_) (by positivity) (Nat.cast_nonneg X3)
            have h210 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 20 := by norm_num
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h210 (by norm_num)) hε_plain)
              hL11_22 (by positivity) (by positivity)
          have h1_muI : 6 * (2 : ℝ) ^ 20 * (((t - Y : ℕ) : ℝ) / (M2 : ℝ)) *
              ε_plain * (Real.log (X3 : ℝ)) ^ 22 ≤
              (X3 : ℝ) * (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) := by
            have hrew_m : 6 * (2 : ℝ) ^ 20 * (((t - Y : ℕ) : ℝ) / (M2 : ℝ)) * ε_plain * (Real.log (X3 : ℝ)) ^ 22 =
                (((t - Y : ℕ) : ℝ) / (M2 : ℝ)) * (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) := by ring
            rw [hrew_m]
            exact mul_le_mul_of_nonneg_right hdens_le (by positivity)
          have hr1 : 16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 5 ≤
              16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8 :=
            mul_le_mul_of_nonneg_left hL5_8 (by positivity)
          have hr2 : 192 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 7 ≤
              192 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8 :=
            mul_le_mul_of_nonneg_left hL7_8 (by positivity)
          have hnn_z : 0 ≤ (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 := by positivity
          have hnn_pl : 0 ≤ (X3 : ℝ) * ((2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) := by positivity
          have hnn_rem : 0 ≤ ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8 := by positivity
          have hX3_dist :
              (X3 : ℝ) * (ε_log + 3 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
              (X3 : ℝ) * (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
              (X3 : ℝ) * ((2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) =
              (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) := by ring
          dsimp only [P_c, sqZ] at hlow_g1 hmuI_g1 ⊢
          dsimp only [E_unit]
          linarith only [hbv_est, hnotsf_bd, htail_g1, hlow_g1, hmuI_g1, h1_low, h1_muI, hr1, hr2,
            hnn_z, hnn_pl, hnn_rem, hX3_dist]
        exact htotal_g1.trans (le_mul_of_one_le_left hE_unit_nn hM2_pow5)
      · -- Case 2: `Squarefree g` and `2 ≤ g` (`g = Nat.gcd c M2`)
        have hg2' : 2 ≤ g := hg2
        have hg_lt_Y : g < Y :=
          lt_of_le_of_lt hg_le_M2 (lt_of_lt_of_le h2q_lt_T hT_le_Y)
        have htaug_le_M2 : tau g ≤ (M2 : ℝ) := by
          unfold tau
          have hsub : g.divisors ⊆ Icc 1 M2 := fun d hd =>
            mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
              (Nat.le_of_dvd hg1 (Nat.mem_divisors.mp hd).1).trans hg_le_M2⟩
          exact_mod_cast (card_le_card hsub).trans (by simp [Nat.card_Icc])
        let M_g : ℕ := M2 / g
        let c_g : ℕ := c / g
        have hMg_mul : g * M_g = M2 := Nat.mul_div_cancel' hg_M2
        have hcg_mul : g * c_g = c := Nat.mul_div_cancel' hg_c
        have hcop_cg : Nat.Coprime c_g M_g := Nat.coprime_div_gcd_div_gcd hg1
        let Y_g : ℕ := Y / g
        let t_g : ℕ := t / g
        have hYg1 : 1 ≤ Y_g := Nat.div_pos hg_lt_Y.le hg1
        have hYg_le_tg : Y_g ≤ t_g := Nat.div_le_div_right hYt.le
        have htg_X3 : t_g ≤ X3 := (Nat.div_le_self t g).trans (htM.trans hM_le_3X)
        -- Bijection `m = g * m'` from `(Ioc Y t).filter (ModEq M2 · c ∧ Squarefree)`
        -- onto `(Ioc Y_g t_g).filter (fun m' => ModEq M_g m' c_g ∧ Coprime m' g ∧ Squarefree m')`
        -- where `vonMangoldt (g * m') = 0` identically
        let S'_c := (Ioc Y_g t_g).filter
          (fun m' => Nat.ModEq M_g m' c_g ∧ Nat.Coprime m' g ∧ Squarefree m')
        have hbij_g :
            (∑ m ∈ (Ioc Y t).filter (fun m => Nat.ModEq M2 m c ∧ Squarefree m),
              boundedSqPresieve T ρ₂ m * K_UVY U V Y m) =
            ∑ m' ∈ S'_c,
              boundedSqPresieve T ρ₂ (g * m') *
                (-WeightedPan.low (g * m') Y +
                  muTypeI U V (g * m') * (Real.log (g : ℝ) + Real.log (m' : ℝ))) := by
          refine sum_bij' (fun m _ => m / g) (fun m' _ => g * m') ?_ ?_ ?_ ?_ ?_
          · intro m hm; dsimp only
            obtain ⟨hIo, hmod, hsf⟩ := mem_filter.mp hm
            obtain ⟨hYm, hmt⟩ := mem_Ioc.mp hIo
            have hmc_mod : m % M2 = c := by
              have h1 : m % M2 = c % M2 := hmod
              rwa [Nat.mod_eq_of_lt hc_lt] at h1
            have hg_dvd_m : g ∣ m := by
              have hdiv := Nat.div_add_mod m M2
              rw [hmc_mod] at hdiv
              rw [← hdiv]
              exact dvd_add (dvd_mul_of_dvd_left hg_M2 _) hg_c
            have hgm_eq : g * (m / g) = m := Nat.mul_div_cancel' hg_dvd_m
            have hYg_lt : Y_g < m / g := by
              by_contra hle
              have : g * (m / g) ≤ g * Y_g := Nat.mul_le_mul_left g (not_lt.mp hle)
              have : m ≤ Y := (hgm_eq ▸ this).trans (Nat.mul_div_le Y g)
              omega
            have hmg_le : m / g ≤ t_g := Nat.div_le_div_right hmt
            have hmod_Mg : Nat.ModEq M_g (m / g) c_g := by
              change (m / g) % M_g = c_g % M_g
              have hmul_mod : g * ((m / g) % M_g) = g * (c_g % M_g) := by
                rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left, hgm_eq, hMg_mul, hcg_mul]
                exact hmod
              exact Nat.eq_of_mul_eq_mul_left hg1 hmul_mod
            obtain ⟨hcop_gm', _, hsf_m'⟩ := (Nat.squarefree_mul_iff.mp (hgm_eq.symm ▸ hsf))
            exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hYg_lt, hmg_le⟩, hmod_Mg, hcop_gm'.symm, hsf_m'⟩
          · intro m' hm'; dsimp only
            obtain ⟨hIo', hmod', hcop', hsf'⟩ := mem_filter.mp hm'
            obtain ⟨hlo', hhi'⟩ := mem_Ioc.mp hIo'
            have hY_lt_gm' : Y < g * m' := by
              have h1 : g * (Y_g + 1) ≤ g * m' := Nat.mul_le_mul_left g hlo'
              have h2 := Nat.div_add_mod Y g
              have h3 := Nat.mod_lt Y hg1
              dsimp [Y_g] at h1; rw [mul_add, mul_one] at h1; omega
            have hgm'_le_t : g * m' ≤ t :=
              (Nat.mul_le_mul_left g hhi').trans (Nat.mul_div_le t g)
            have hmod_M2 : Nat.ModEq M2 (g * m') c := by
              change (g * m') % M2 = c % M2
              rw [← hMg_mul, ← hcg_mul, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
              exact congrArg (g * ·) hmod'
            have hsf_gm' : Squarefree (g * m') :=
              Nat.squarefree_mul_iff.mpr ⟨hcop'.symm, hsfg, hsf'⟩
            exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hY_lt_gm', hgm'_le_t⟩, hmod_M2, hsf_gm'⟩
          · intro m hm; dsimp only
            obtain ⟨_, hmod, _⟩ := mem_filter.mp hm
            have hmc_mod : m % M2 = c := by
              have h1 : m % M2 = c % M2 := hmod
              rwa [Nat.mod_eq_of_lt hc_lt] at h1
            have hg_dvd_m : g ∣ m := by
              rw [← Nat.div_add_mod m M2, hmc_mod]
              exact dvd_add (dvd_mul_of_dvd_left hg_M2 _) hg_c
            exact Nat.mul_div_cancel' hg_dvd_m
          · intro m' _; dsimp only; exact Nat.mul_div_right m' hg1
          · intro m hm; dsimp only
            obtain ⟨hIo, hmod, hsf⟩ := mem_filter.mp hm
            have hYm : Y < m := (mem_Ioc.mp hIo).1
            have hmc_mod : m % M2 = c := by
              have h1 : m % M2 = c % M2 := hmod
              rwa [Nat.mod_eq_of_lt hc_lt] at h1
            have hg_dvd_m : g ∣ m := by
              rw [← Nat.div_add_mod m M2, hmc_mod]
              exact dvd_add (dvd_mul_of_dvd_left hg_M2 _) hg_c
            have hgm_eq : g * (m / g) = m := Nat.mul_div_cancel' hg_dvd_m
            have hnot_pr : ¬ m.Prime := by
              intro hp
              rcases hp.eq_one_or_self_of_dvd g hg_dvd_m with h1 | hself
              · omega
              · omega
            have hnpp : ¬ IsPrimePow m := fun hpp =>
              hnot_pr (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf, hpp⟩)
            have hm'_pos : 0 < m / g := Nat.div_pos ((le_of_lt hg_lt_Y).trans hYm.le) hg1
            rw [hgm_eq, K_UVY_gt_Y_eq hU_le_Y hV_le_Y hYm, vonMangoldt_eq_zero_iff.mpr hnpp,
              zero_sub]
            have hlog_mul : Real.log (m : ℝ) = Real.log (g : ℝ) + Real.log ((m / g : ℕ) : ℝ) := by
              conv_lhs => rw [← hgm_eq, Nat.cast_mul]
              exact Real.log_mul (by exact_mod_cast (show g ≠ 0 by omega))
                (by exact_mod_cast hm'_pos.ne')
            rw [hlog_mul]
        rw [hbij_g]
        -- Partition `S'_c` into reduced residue classes `b = m' % M2 ∈ B_c`
        let B_c := (range M2).filter (fun b => Nat.ModEq M_g b c_g ∧ Nat.Coprime b g)
        have hBc_cop : ∀ b ∈ B_c, Nat.Coprime b M2 := by
          intro b hb
          obtain ⟨_, hbm, hbg⟩ := mem_filter.mp hb
          have hb_Mg : Nat.Coprime b M_g := by
            have hgcd_eq : Nat.gcd b M_g = Nat.gcd c_g M_g := by
              calc Nat.gcd b M_g = Nat.gcd M_g b := Nat.gcd_comm b M_g
                _ = Nat.gcd (b % M_g) M_g := Nat.gcd_rec M_g b
                _ = Nat.gcd (c_g % M_g) M_g := by rw [show b % M_g = c_g % M_g from hbm]
                _ = Nat.gcd M_g c_g := (Nat.gcd_rec M_g c_g).symm
                _ = Nat.gcd c_g M_g := Nat.gcd_comm M_g c_g
            exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd_eq.trans hcop_cg.gcd_eq_one)
          rw [← hMg_mul]
          exact Nat.coprime_mul_iff_right.mpr ⟨hbg, hb_Mg⟩
        have hmaps_b : ∀ m' ∈ S'_c, m' % M2 ∈ B_c := by
          intro m' hm'
          obtain ⟨_, hmod', hcop', _⟩ := mem_filter.mp hm'
          have hm'_b : Nat.ModEq M2 m' (m' % M2) := Nat.mod_modEq m' M2 |> fun h => h.symm
          have hb_Mg : Nat.ModEq M_g (m' % M2) c_g :=
            (hm'_b.symm.of_dvd ⟨g, by rw [mul_comm]; exact hMg_mul.symm⟩).trans hmod'
          have hb_g : Nat.Coprime (m' % M2) g := by
            have hmg : Nat.ModEq g (m' % M2) m' :=
              hm'_b.symm.of_dvd ⟨M_g, hMg_mul.symm⟩
            have hgcd_eq : Nat.gcd (m' % M2) g = Nat.gcd m' g := by
              calc Nat.gcd (m' % M2) g = Nat.gcd g (m' % M2) := Nat.gcd_comm _ g
                _ = Nat.gcd ((m' % M2) % g) g := Nat.gcd_rec g _
                _ = Nat.gcd (m' % g) g := by rw [show (m' % M2) % g = m' % g from hmg]
                _ = Nat.gcd g m' := (Nat.gcd_rec g m').symm
                _ = Nat.gcd m' g := Nat.gcd_comm g m'
            exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd_eq.trans hcop'.gcd_eq_one)
          exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m' hM2_pos), hb_Mg, hb_g⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_b]
        let B_sub : ℝ := ((M2 : ℕ) : ℝ) ^ 4 * E_unit
        have hB_sub_nn : 0 ≤ B_sub := mul_nonneg (pow_nonneg (Nat.cast_nonneg M2) 4) hE_unit_nn
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B_sub ?_).trans ?_)
        · intro b hb
          have hcop_bM2 : Nat.Coprime b M2 := hBc_cop b hb
          obtain ⟨hb_rng, hb_Mg, hb_g⟩ := mem_filter.mp hb
          have hb_lt : b < M2 := mem_range.mp hb_rng
          let P'_b := (Ioc Y_g t_g).filter (fun m' => Nat.ModEq M2 m' b)
          -- Every `m' ∈ P'_b` satisfies `Nat.Coprime m' g` (even without `Squarefree m'`)
          have hm'_cop_g : ∀ m' ∈ P'_b, Nat.Coprime m' g := by
            intro m' hm'
            have hmod_b : Nat.ModEq M2 m' b := (mem_filter.mp hm').2
            have hmg : Nat.ModEq g m' b := hmod_b.of_dvd hg_M2
            have hgcd_eq : Nat.gcd m' g = Nat.gcd b g := by
              calc Nat.gcd m' g = Nat.gcd g m' := Nat.gcd_comm m' g
                _ = Nat.gcd (m' % g) g := Nat.gcd_rec g m'
                _ = Nat.gcd (b % g) g := by rw [show m' % g = b % g from hmg]
                _ = Nat.gcd g b := (Nat.gcd_rec g b).symm
                _ = Nat.gcd b g := Nat.gcd_comm g b
            exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd_eq.trans hb_g.gcd_eq_one)
          have hfib_b_eq : S'_c.filter (fun m' => m' % M2 = b) = P'_b.filter Squarefree := by
            ext m'; simp only [S'_c, P'_b, mem_filter]
            constructor
            · rintro ⟨⟨hIo', _, _, hsf'⟩, hmb⟩
              exact ⟨⟨hIo', by change m' % M2 = b % M2; rw [hmb, Nat.mod_eq_of_lt hb_lt]⟩, hsf'⟩
            · rintro ⟨⟨hIo', hmod_b⟩, hsf'⟩
              have hmb : m' % M2 = b := by
                have h1 : m' % M2 = b % M2 := hmod_b
                rwa [Nat.mod_eq_of_lt hb_lt] at h1
              have hmod_Mg : Nat.ModEq M_g m' c_g :=
                (hmod_b.of_dvd ⟨g, by rw [mul_comm]; exact hMg_mul.symm⟩).trans hb_Mg
              exact ⟨⟨hIo', hmod_Mg, hm'_cop_g m' (mem_filter.mpr ⟨hIo', hmod_b⟩), hsf'⟩, hmb⟩
          let ρ'_g := divRho g T ρ₂
          have hρ'g_sf : ∀ v, ¬ Squarefree v → ρ'_g v = 0 := fun _ hv => divRho_not_squarefree hρ_sf hv
          have hρ'g_bd : ∀ v ∈ Icc 1 T, |ρ'_g v| ≤ tau g := divRho_abs_le hg1 hρ_bd
          have hBρ_nn : 0 ≤ tau g := tau_nonneg g
          -- Rewrite `boundedSqPresieve T ρ₂ (g * m') = boundedSqPresieve T ρ'_g m'` on `P'_b.filter Squarefree`
          have hcongr_Fg : (∑ m' ∈ S'_c.filter (fun m' => m' % M2 = b),
              boundedSqPresieve T ρ₂ (g * m') *
                (-WeightedPan.low (g * m') Y +
                  muTypeI U V (g * m') * (Real.log (g : ℝ) + Real.log (m' : ℝ)))) =
              ∑ m' ∈ P'_b,
                (boundedSqPresieve T ρ'_g m' *
                  (-(∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * WeightedPan.low m' (Y / g₁)) +
                    (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                      ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
                    (∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                      (moebius z.1 : ℝ) * (moebius z.2 : ℝ) * muTypeI (U / z.1) (V / z.2) m') *
                      (Real.log (g : ℝ) + Real.log (m' : ℝ)))) *
                (if Squarefree m' then (1 : ℝ) else 0) := by
            rw [hfib_b_eq, sum_filter]
            refine sum_congr rfl fun m' hm'P => ?_
            by_cases hsf : Squarefree m'
            · simp only [if_pos hsf, mul_one]
              have hm'1 : 1 ≤ m' := lt_of_le_of_lt (Nat.zero_le Y_g) (mem_Ioc.mp (mem_filter.mp hm'P).1).1
              have hcop' := hm'_cop_g m' hm'P
              rw [presieve_sqfree_mul_eq hg1 hm'1 hcop' ρ₂,
                low_sqfree_mul_split hg1 hm'1 hcop',
                muTypeI_sqfree_mul_split hg1 hsfg hm'1 hcop']
              ring
            · simp only [if_neg hsf, mul_zero]
          rw [hcongr_Fg]
          -- Replace `if Squarefree m' then 1 else 0` on `P'_b` by `sqZ m'`
          let sqZ (m' : ℕ) : ℝ := ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0
          let F_exp (m' : ℕ) : ℝ :=
            boundedSqPresieve T ρ'_g m' *
              (-(∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * WeightedPan.low m' (Y / g₁)) +
                (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                  ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
                (∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                  (moebius z.1 : ℝ) * (moebius z.2 : ℝ) * muTypeI (U / z.1) (V / z.2) m') *
                  (Real.log (g : ℝ) + Real.log (m' : ℝ)))
          have hP'b_sub : P'_b ⊆ Icc 1 X3 := fun m' hm' => by
            obtain ⟨hlo', hhi'⟩ := mem_Ioc.mp (mem_filter.mp hm').1
            exact mem_Icc.mpr ⟨by omega, hhi'.trans htg_X3⟩
          have hFexp_bd : ∀ m' ∈ P'_b,
              |F_exp m'| ≤ (4 * ((M2 : ℕ) : ℝ) ^ 4) * (Real.log (X3 : ℝ)) ^ 2 * (tau m') ^ 4 := by
            intro m' hm'
            obtain ⟨hm'1, hm'X3⟩ := mem_Icc.mp (hP'b_sub hm')
            have hm'_ne : m' ≠ 0 := by omega
            have hW_bd : |boundedSqPresieve T ρ'_g m'| ≤ (tau g) ^ 2 * (tau m') ^ 2 := by
              unfold boundedSqPresieve
              rw [abs_of_nonneg (sq_nonneg _)]
              have h1 : |∑ u ∈ m'.divisors.filter (fun u => u ≤ T), ρ'_g u| ≤ tau g * tau m' := by
                refine (abs_sum_le_sum_abs _ _).trans ?_
                refine (sum_le_card_nsmul _ _ (tau g) fun u hu => ?_).trans ?_
                · obtain ⟨hd, huT⟩ := mem_filter.mp hu
                  exact hρ'g_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, huT⟩)
                · rw [nsmul_eq_mul, mul_comm]; unfold tau
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _)) (Nat.cast_nonneg _)
              rw [← mul_pow, ← sq_abs (∑ u ∈ _, ρ'_g u)]
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            have htau_m1 : (1 : ℝ) ≤ tau m' := by
              unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm'_ne⟩
            have htm2 : tau m' ≤ (tau m') ^ 2 := by nlinarith only [htau_m1]
            have hL2 : Real.log (X3 : ℝ) ≤ (Real.log (X3 : ℝ)) ^ 2 := by nlinarith only [hl_X3]
            have hlow1_bd : |∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * WeightedPan.low m' (Y / g₁)| ≤
                tau g * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 := by
              refine (abs_sum_le_sum_abs _ _).trans ?_
              refine (sum_le_card_nsmul _ _ ((tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2) fun g₁ _ => ?_).trans ?_
              · rw [abs_mul]
                have hmu : |(moebius g₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                have hlw : |WeightedPan.low m' (Y / g₁)| ≤ (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 := by
                  unfold WeightedPan.low; rw [← sum_filter]
                  refine (abs_sum_le_sum_abs _ _).trans ?_
                  refine (sum_le_card_nsmul _ _ (Real.log (X3 : ℝ)) fun d₀ hd₀ => ?_).trans ?_
                  · obtain ⟨hd2, hdY⟩ := mem_Icc.mp (mem_filter.mp hd₀).1
                    exact BadModulus.weight_bound (by omega) ((hdY.trans (Nat.div_le_self Y g₁)).trans (hYX.trans hX0_X3))
                  · rw [nsmul_eq_mul]
                    have hc : (((Icc 2 (Y / g₁)).filter (fun d₀ => d₀ ∣ m')).card : ℝ) ≤ tau m' := by
                      unfold tau
                      exact_mod_cast card_le_card fun d₀ hd₀ =>
                        Nat.mem_divisors.mpr ⟨(mem_filter.mp hd₀).2, hm'_ne⟩
                    exact mul_le_mul (hc.trans htm2) hL2 (by linarith [hl_X3]) (sq_nonneg _)
                exact (mul_le_mul hmu hlw (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
              · rw [nsmul_eq_mul]; unfold tau; exact le_of_eq (by ring)
            have hlow2_bd : |∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0| ≤
                tau g * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 := by
              refine (abs_sum_le_sum_abs _ _).trans ?_
              refine (sum_le_card_nsmul _ _ ((tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2) fun g₁ hg₁ => ?_).trans ?_
              · rw [abs_mul, abs_mul]
                have hg₁_pos := Nat.pos_of_mem_divisors hg₁
                have hg₁_X3 : g₁ ≤ X3 :=
                  (Nat.le_of_dvd hg1 (Nat.mem_divisors.mp hg₁).1).trans
                    (hg_le_M2.trans (h2q_lt_T.le.trans (hT_le_Y.trans (hYX.trans hX0_X3))))
                have hmu : |(moebius g₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                have hlg₁ : |Real.log (g₁ : ℝ)| ≤ (Real.log (X3 : ℝ)) ^ 2 := by
                  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hg₁_pos))]
                  exact (Real.log_le_log (by exact_mod_cast hg₁_pos) (by exact_mod_cast hg₁_X3)).trans hL2
                have hd₁_bd : |∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0| ≤ (tau m') ^ 2 := by
                  rw [← sum_filter]
                  refine (abs_sum_le_sum_abs _ _).trans ?_
                  refine (sum_le_card_nsmul _ _ (1 : ℝ) fun d₁ _ => by exact_mod_cast abs_moebius_le_one).trans ?_
                  rw [nsmul_eq_mul, mul_one]
                  have hc : (((Icc 1 (Y / g₁)).filter (fun d₁ => d₁ ∣ m')).card : ℝ) ≤ tau m' := by
                    unfold tau
                    exact_mod_cast card_le_card fun d₁ hd₁ =>
                      Nat.mem_divisors.mpr ⟨(mem_filter.mp hd₁).2, hm'_ne⟩
                  exact hc.trans htm2
                calc |(moebius g₁ : ℝ)| * |Real.log (g₁ : ℝ)| * _
                    ≤ 1 * (Real.log (X3 : ℝ)) ^ 2 * (tau m') ^ 2 :=
                      mul_le_mul (mul_le_mul hmu hlg₁ (abs_nonneg _) zero_le_one)
                        hd₁_bd (abs_nonneg _) (by positivity)
                  _ = (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 := by ring
              · rw [nsmul_eq_mul]; unfold tau; exact le_of_eq (by ring)
            have hmuI_g_bd : |(∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                (moebius z.1 : ℝ) * (moebius z.2 : ℝ) * muTypeI (U / z.1) (V / z.2) m') *
                (Real.log (g : ℝ) + Real.log (m' : ℝ))| ≤
                2 * (tau g) ^ 2 * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 := by
              rw [abs_mul]
              have hg_X3 : g ≤ X3 := hg_le_M2.trans (h2q_lt_T.le.trans (hT_le_Y.trans (hYX.trans hX0_X3)))
              have hlog_gm : |Real.log (g : ℝ) + Real.log (m' : ℝ)| ≤ 2 * (Real.log (X3 : ℝ)) ^ 2 := by
                have hlg0 : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg1)
                have hlm0 : 0 ≤ Real.log (m' : ℝ) := Real.log_nonneg (by exact_mod_cast hm'1)
                have hlg : Real.log (g : ℝ) ≤ Real.log (X3 : ℝ) :=
                  Real.log_le_log (by exact_mod_cast hg1) (by exact_mod_cast hg_X3)
                have hlm : Real.log (m' : ℝ) ≤ Real.log (X3 : ℝ) :=
                  Real.log_le_log (by exact_mod_cast hm'1) (by exact_mod_cast hm'X3)
                rw [abs_of_nonneg (add_nonneg hlg0 hlm0)]; linarith only [hlg, hlm, hL2]
              have hz_bd : |∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                  (moebius z.1 : ℝ) * (moebius z.2 : ℝ) * muTypeI (U / z.1) (V / z.2) m'| ≤
                  (tau g) ^ 2 * (tau m') ^ 2 := by
                refine (abs_sum_le_sum_abs _ _).trans ?_
                refine (sum_le_card_nsmul _ _ ((tau m') ^ 2) fun z _ => ?_).trans ?_
                · rw [abs_mul, abs_mul]
                  have h1 : |(moebius z.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                  have h2 : |(moebius z.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                  have h3 : |muTypeI (U / z.1) (V / z.2) m'| ≤ (tau m') ^ 2 := by
                    rw [muTypeI_eq_neg_rect_sum _ _ hm'1, abs_neg]
                    refine (abs_sum_le_sum_abs _ _).trans ?_
                    refine (sum_le_card_nsmul _ _ (1 : ℝ) fun w _ => ?_).trans ?_
                    · rw [abs_mul]
                      have hw1 : |(moebius w.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                      have hw2 : |(moebius w.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                      exact (mul_le_mul hw1 hw2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                    · rw [nsmul_eq_mul, mul_one]
                      have hsub : (Icc 1 (U / z.1) ×ˢ Icc 1 (V / z.2)).filter (fun w => w.1 * w.2 ∣ m') ⊆
                          m'.divisors ×ˢ m'.divisors := fun w hw =>
                        mem_product.mpr
                          ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right w.1 w.2) (mem_filter.mp hw).2, hm'_ne⟩,
                           Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left w.2 w.1) (mem_filter.mp hw).2, hm'_ne⟩⟩
                      have hc : (((Icc 1 (U / z.1) ×ˢ Icc 1 (V / z.2)).filter (fun w => w.1 * w.2 ∣ m')).card : ℝ) ≤
                          ((m'.divisors ×ˢ m'.divisors).card : ℝ) := by exact_mod_cast card_le_card hsub
                      simpa only [card_product, Nat.cast_mul, tau, sq] using hc
                  calc |(moebius z.1 : ℝ)| * |(moebius z.2 : ℝ)| * _
                      ≤ 1 * 1 * (tau m') ^ 2 :=
                        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
                    _ = (tau m') ^ 2 := by ring
                · rw [nsmul_eq_mul]
                  have hc : (((g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2)).card : ℝ) ≤
                      (tau g) ^ 2 := by
                    have h1 : (((g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2)).card : ℝ) ≤
                        ((g.divisors ×ˢ g.divisors).card : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
                    simpa only [card_product, Nat.cast_mul, tau, sq] using h1
                  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
              calc _ ≤ ((tau g) ^ 2 * (tau m') ^ 2) * (2 * (Real.log (X3 : ℝ)) ^ 2) :=
                    mul_le_mul hz_bd hlog_gm (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                _ = 2 * (tau g) ^ 2 * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 := by ring
            have htaug1 : (1 : ℝ) ≤ tau g := by
              unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
            have htg_sq : tau g ≤ (tau g) ^ 2 := by nlinarith only [htaug1]
            have htg4 : (tau g) ^ 4 ≤ ((M2 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ hBρ_nn htaug_le_M2 4
            dsimp [F_exp]; rw [abs_mul]
            have h3sum : |-(∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * WeightedPan.low m' (Y / g₁)) +
                (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                  ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
                (∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                  (moebius z.1 : ℝ) * (moebius z.2 : ℝ) * muTypeI (U / z.1) (V / z.2) m') *
                  (Real.log (g : ℝ) + Real.log (m' : ℝ))| ≤
                4 * (tau g) ^ 2 * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 := by
              have ht := (abs_add_le
                (-(∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * WeightedPan.low m' (Y / g₁)) +
                  (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                    ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0))
                ((∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                  (moebius z.1 : ℝ) * (moebius z.2 : ℝ) * muTypeI (U / z.1) (V / z.2) m') *
                  (Real.log (g : ℝ) + Real.log (m' : ℝ)))).trans
                (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le hlow1_bd) hlow2_bd)) hmuI_g_bd)
              have hup : tau g * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 ≤
                  (tau g) ^ 2 * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htg_sq (sq_nonneg _)) (sq_nonneg _)
              linarith
            calc |boundedSqPresieve T ρ'_g m'| * _
                ≤ ((tau g) ^ 2 * (tau m') ^ 2) * (4 * (tau g) ^ 2 * (tau m') ^ 2 * (Real.log (X3 : ℝ)) ^ 2) :=
                  mul_le_mul hW_bd h3sum (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              _ = 4 * (tau g) ^ 4 * (Real.log (X3 : ℝ)) ^ 2 * (tau m') ^ 4 := by ring
              _ ≤ (4 * ((M2 : ℕ) : ℝ) ^ 4) * (Real.log (X3 : ℝ)) ^ 2 * (tau m') ^ 4 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htg4 zero_le_four) (sq_nonneg _))
                    (pow_nonneg (tau_nonneg m') 4)
          have htail_g2 : |(∑ m' ∈ P'_b, F_exp m' * (if Squarefree m' then (1 : ℝ) else 0)) -
              (∑ m' ∈ P'_b, F_exp m' * sqZ m')| ≤
              4 * ((M2 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 := by
            rw [← sum_sub_distrib]
            simpa only [← mul_sub, mul_assoc] using
              fiber_high_sqfactor_tail hl_X3 hZ1 (hZX.trans hX0_X3) le_rfl
                (show 0 ≤ 4 * ((M2 : ℕ) : ℝ) ^ 4 by positivity) P'_b hP'b_sub F_exp hFexp_bd
          -- Now evaluate `∑ m' ∈ P'_b, F_exp m' * sqZ m'` by swapping `g₁` and `z` outside `m' ∈ P'_b`
          -- and using `∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) = 0` (`2 ≤ g`) to kill the `low` main term
          have hmu_div_zero : (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ)) = 0 := by
            have hmz := congrArg (fun f : AF => f g) coe_moebius_mul_coe_zeta
            dsimp only at hmz
            rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne (by omega : g ≠ 1)] at hmz
            simpa using hmz
          let main_const : ℝ := (ρ'_g 1) ^ 2 * (((t_g - Y_g : ℕ) : ℝ) / (M2.totient : ℝ))
          have hexp_b_split : (∑ m' ∈ P'_b, F_exp m' * sqZ m') =
              -(∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) *
                ((∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' * WeightedPan.low m' (Y / g₁)) -
                  main_const)) +
              (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                  ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)) +
              (∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                (moebius z.1 : ℝ) * (moebius z.2 : ℝ) *
                  (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                    muTypeI (U / z.1) (V / z.2) m' * (Real.log (g : ℝ) + Real.log (m' : ℝ)))) := by
            have hzero_main : (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * main_const) = 0 := by
              rw [← sum_mul, hmu_div_zero, zero_mul]
            have h1 : (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) *
                ((∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' * WeightedPan.low m' (Y / g₁)) -
                  main_const)) =
                ∑ m' ∈ P'_b, ∑ g₁ ∈ g.divisors,
                  (moebius g₁ : ℝ) * (sqZ m' * boundedSqPresieve T ρ'_g m' * WeightedPan.low m' (Y / g₁)) := by
              simp only [mul_sub, sum_sub_distrib, hzero_main, sub_zero, mul_sum]
              rw [sum_comm]
            have h2 : (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                  ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)) =
                ∑ m' ∈ P'_b, ∑ g₁ ∈ g.divisors,
                  (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                    (sqZ m' * boundedSqPresieve T ρ'_g m' *
                      ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) := by
              simp only [mul_sum]; rw [sum_comm]
            have h3 : (∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                (moebius z.1 : ℝ) * (moebius z.2 : ℝ) *
                  (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                    muTypeI (U / z.1) (V / z.2) m' * (Real.log (g : ℝ) + Real.log (m' : ℝ)))) =
                ∑ m' ∈ P'_b, ∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                  (moebius z.1 : ℝ) * (moebius z.2 : ℝ) *
                    (sqZ m' * boundedSqPresieve T ρ'_g m' *
                      muTypeI (U / z.1) (V / z.2) m' * (Real.log (g : ℝ) + Real.log (m' : ℝ))) := by
              simp only [mul_sum]; rw [sum_comm]
            rw [h1, h2, h3, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun m' _ => ?_
            dsimp only [F_exp]
            rw [show ∀ (P A B C R S : ℝ), P * (-A + B + C * R) * S = -((S * P) * A) + (S * P) * B + C * (P * R * S) from
              fun _ _ _ _ _ _ => by ring]
            congr 1
            · congr 1
              · congr 1
                rw [Finset.mul_sum g.divisors]
                exact sum_congr rfl fun g₁ _ => by ring
              · rw [Finset.mul_sum g.divisors]
                exact sum_congr rfl fun g₁ _ => by ring
            · rw [sum_mul]
              exact sum_congr rfl fun z _ => by ring
          have hdens_g_le : (((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) ≤ (X3 : ℝ) := by
            have htX3 : ((t_g - Y_g : ℕ) : ℝ) ≤ (X3 : ℝ) := by
              exact_mod_cast (Nat.sub_le t_g Y_g).trans htg_X3
            exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hM2_1)).trans htX3
          have hL10_21 : (Real.log (X3 : ℝ)) ^ 10 ≤ (Real.log (X3 : ℝ)) ^ 21 :=
            pow_le_pow_right₀ hl_X3 (by decide)
          have hL11_22 : (Real.log (X3 : ℝ)) ^ 11 ≤ (Real.log (X3 : ℝ)) ^ 22 :=
            pow_le_pow_right₀ hl_X3 (by decide)
          have hL4_7 : (Real.log (X3 : ℝ)) ^ 4 ≤ (Real.log (X3 : ℝ)) ^ 7 :=
            pow_le_pow_right₀ hl_X3 (by decide)
          have hL5_8 : (Real.log (X3 : ℝ)) ^ 5 ≤ (Real.log (X3 : ℝ)) ^ 8 :=
            pow_le_pow_right₀ hl_X3 (by decide)
          have hL7_8 : (Real.log (X3 : ℝ)) ^ 7 ≤ (Real.log (X3 : ℝ)) ^ 8 :=
            pow_le_pow_right₀ hl_X3 (by decide)
          have htg2_M2 : (tau g) ^ 2 ≤ ((M2 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hBρ_nn htaug_le_M2 2
          have hM2_1r : (1 : ℝ) ≤ (M2 : ℕ) := by exact_mod_cast hM2_1
          -- Bound the 3 sums over `g₁` and `z`
          have hS1_bd : |∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) *
              ((∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' * WeightedPan.low m' (Y / g₁)) -
                main_const)| ≤
              ((M2 : ℕ) : ℝ) ^ 4 * (
                (X3 : ℝ) * (ε_log + 3 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
            let B1 : ℝ := ((M2 : ℕ) : ℝ) ^ 2 * (
              (X3 : ℝ) * (ε_log + 3 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
              16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8)
            refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B1 fun g₁ hg₁ => ?_).trans ?_)
            · rw [abs_mul]
              have hmu : |(moebius g₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have hg₁_I : g₁ ∈ Icc 1 M2 :=
                mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg₁,
                  (Nat.le_of_dvd hg1 (Nat.mem_divisors.mp hg₁).1).trans hg_le_M2⟩
              have hWTZ : 1 ≤ (Y / g₁) / (T * T * Z₀) := by
                have hg₁_pos := (mem_Icc.mp hg₁_I).1
                have hg₁_M2 := (mem_Icc.mp hg₁_I).2
                rw [Nat.div_div_eq_div_mul]
                have hTTZ1 : 1 ≤ T * T * Z₀ := Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1
                have hle : g₁ * (T * T * Z₀) ≤ M2 * (T * T * Z₀) := Nat.mul_le_mul_right _ hg₁_M2
                have hM2_mul : M2 * (T * T * Z₀) ≤ Y := (Nat.le_div_iff_mul_le hTTZ1).mp h2q_YTZ
                exact Nat.div_pos (hle.trans hM2_mul) (Nat.mul_pos hg₁_pos hTTZ1)
              have hlw := reduced_class_sieved_low_approx (X := X3) (M := M2) (b := b)
                (T := T) (Z₀ := Z₀) (W := Y / g₁) (Y' := Y_g) (s' := t_g)
                (B_ρ := tau g) (ε_log := ε_log) (ε_plain := ε_plain)
                hl_X3 hM2_1 hcop_bM2 hT1 hZ1 (hTTZ_X.trans hX0_X3)
                ((Nat.div_le_self Y g₁).trans (hYX.trans hX0_X3)) hWTZ hYg_le_tg
                ρ'_g hBρ_nn hρ'g_sf hρ'g_bd hε_log hε_plain
                (hlogI_q g₁ hg₁_I) (hplain_Y_q g₁ hg₁_I)
              refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans (hlw.trans ?_)
              dsimp [B1]
              have h210 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 20 := by norm_num
              have ha1 : (tau g) ^ 2 * (((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) *
                  (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X3 : ℝ)) ^ 11) ≤
                  ((M2 : ℕ) : ℝ) ^ 2 * ((X3 : ℝ) *
                    (ε_log + 3 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22)) := by
                rw [mul_assoc]
                refine mul_le_mul htg2_M2 (mul_le_mul hdens_g_le (add_le_add le_rfl ?_) (by positivity) (Nat.cast_nonneg X3))
                  (by positivity) (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h210 (by norm_num)) hε_plain)
                  hL11_22 (by positivity) (by positivity)
              have ha2 : 16 * (tau g) ^ 2 * ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 5 ≤
                  ((M2 : ℕ) : ℝ) ^ 2 * (16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
                have hdiv_Y : ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) ≤ ((T * T * Z₀ * Y : ℕ) : ℝ) := by
                  exact_mod_cast Nat.mul_le_mul_left _ (Nat.div_le_self Y g₁)
                calc 16 * (tau g) ^ 2 * ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 5
                    = (tau g) ^ 2 * (16 * ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 5) := by ring
                  _ ≤ ((M2 : ℕ) : ℝ) ^ 2 * (16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) :=
                      mul_le_mul htg2_M2
                        (mul_le_mul (mul_le_mul_of_nonneg_left hdiv_Y (by norm_num)) hL5_8 (by positivity) (by positivity))
                        (by positivity) (by positivity)
              linarith
            · rw [nsmul_eq_mul]; change tau g * B1 ≤ _
              have htg_M22 : tau g ≤ ((M2 : ℕ) : ℝ) ^ 2 :=
                htaug_le_M2.trans (by simpa [sq] using le_mul_of_one_le_right (Nat.cast_nonneg M2) hM2_1r)
              have hB1_nn : 0 ≤ B1 := by dsimp [B1]; positivity
              exact (mul_le_mul_of_nonneg_right htg_M22 hB1_nn).trans_eq (by dsimp [B1]; ring)
          have hS2_bd : |∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
              (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)| ≤
              ((M2 : ℕ) : ℝ) ^ 4 * (
                (X3 : ℝ) * (1 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
            let B2 : ℝ := ((M2 : ℕ) : ℝ) ^ 2 * (
              (X3 : ℝ) * ((2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
              16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8)
            refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B2 fun g₁ hg₁ => ?_).trans ?_)
            · rw [abs_mul, abs_mul]
              have hmu : |(moebius g₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have hg₁_I : g₁ ∈ Icc 1 M2 :=
                mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg₁,
                  (Nat.le_of_dvd hg1 (Nat.mem_divisors.mp hg₁).1).trans hg_le_M2⟩
              have hg₁_X3 : g₁ ≤ X3 :=
                (mem_Icc.mp hg₁_I).2.trans (h2q_lt_T.le.trans (hT_le_Y.trans (hYX.trans hX0_X3)))
              have hlg₁ : |Real.log (g₁ : ℝ)| ≤ Real.log (X3 : ℝ) := by
                rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hg₁_I).1))]
                exact Real.log_le_log (by exact_mod_cast (mem_Icc.mp hg₁_I).1) (by exact_mod_cast hg₁_X3)
              have hmb := reduced_class_sieved_moebius_bound (X := X3) (M := M2) (b := b)
                (T := T) (Z₀ := Z₀) (W := Y / g₁) (Y' := Y_g) (s' := t_g)
                (B_ρ := tau g) (ε_plain := ε_plain)
                hl_X3 hM2_1 hcop_bM2 hT1 hZ1 (hTTZ_X.trans hX0_X3) hYg_le_tg
                ρ'_g hBρ_nn hρ'g_sf hρ'g_bd hε_plain (hplain_divY_q g₁ hg₁_I)
              have hprod_le : |(moebius g₁ : ℝ)| * |Real.log (g₁ : ℝ)| ≤ Real.log (X3 : ℝ) :=
                (mul_le_mul hmu hlg₁ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
              refine (mul_le_mul hprod_le hmb (abs_nonneg _) (by linarith [hl_X3])).trans ?_
              dsimp [B2]
              have h210 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 20 := by norm_num
              have ha1 : Real.log (X3 : ℝ) * ((tau g) ^ 2 * (2 : ℝ) ^ 10 * (((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) *
                  ε_plain * (Real.log (X3 : ℝ)) ^ 10) ≤
                  ((M2 : ℕ) : ℝ) ^ 2 * ((X3 : ℝ) * ((2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22)) := by
                have hrw : Real.log (X3 : ℝ) * ((tau g) ^ 2 * (2 : ℝ) ^ 10 * (((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) *
                    ε_plain * (Real.log (X3 : ℝ)) ^ 10) =
                    (tau g) ^ 2 * ((((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) *
                      ((2 : ℝ) ^ 10 * ε_plain * ((Real.log (X3 : ℝ)) ^ 10 * Real.log (X3 : ℝ)))) := by ring
                rw [hrw, ← pow_succ]
                exact mul_le_mul htg2_M2
                  (mul_le_mul hdens_g_le
                    (mul_le_mul (mul_le_mul_of_nonneg_right h210 hε_plain) hL11_22 (by positivity) (by positivity))
                    (by positivity) (Nat.cast_nonneg X3))
                  (by positivity) (by positivity)
              have ha2 : Real.log (X3 : ℝ) * (16 * (tau g) ^ 2 * ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) *
                  (Real.log (X3 : ℝ)) ^ 4) ≤
                  ((M2 : ℕ) : ℝ) ^ 2 * (16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
                have hdiv_Y : ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) ≤ ((T * T * Z₀ * Y : ℕ) : ℝ) := by
                  exact_mod_cast Nat.mul_le_mul_left _ (Nat.div_le_self Y g₁)
                have hrw : Real.log (X3 : ℝ) * (16 * (tau g) ^ 2 * ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) *
                    (Real.log (X3 : ℝ)) ^ 4) =
                    (tau g) ^ 2 * (16 * ((T * T * Z₀ * (Y / g₁) : ℕ) : ℝ) *
                      ((Real.log (X3 : ℝ)) ^ 4 * Real.log (X3 : ℝ))) := by ring
                rw [hrw, ← pow_succ]
                exact mul_le_mul htg2_M2
                  (mul_le_mul (mul_le_mul_of_nonneg_left hdiv_Y (by norm_num)) hL5_8 (by positivity) (by positivity))
                  (by positivity) (by positivity)
              linarith
            · rw [nsmul_eq_mul]; change tau g * B2 ≤ _
              have htg_M22 : tau g ≤ ((M2 : ℕ) : ℝ) ^ 2 :=
                htaug_le_M2.trans (by simpa [sq] using le_mul_of_one_le_right (Nat.cast_nonneg M2) hM2_1r)
              have hB2_nn : 0 ≤ B2 := by dsimp [B2]; positivity
              exact (mul_le_mul_of_nonneg_right htg_M22 hB2_nn).trans_eq (by dsimp [B2]; ring)
          have hS3_bd : |∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
              (moebius z.1 : ℝ) * (moebius z.2 : ℝ) *
                (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                  muTypeI (U / z.1) (V / z.2) m' * (Real.log (g : ℝ) + Real.log (m' : ℝ)))| ≤
              ((M2 : ℕ) : ℝ) ^ 4 * (
                (X3 : ℝ) * (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                192 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
            let B3 : ℝ := ((M2 : ℕ) : ℝ) ^ 2 * (
              (X3 : ℝ) * (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
              192 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8)
            refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B3 fun z hz => ?_).trans ?_)
            · rw [abs_mul, abs_mul]
              obtain ⟨hz_pr, _⟩ := mem_filter.mp hz
              obtain ⟨hz1, hz2⟩ := mem_product.mp hz_pr
              have hm1 : |(moebius z.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have hm2 : |(moebius z.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have hz2_I : z.2 ∈ Icc 1 M2 :=
                mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hz2,
                  (Nat.le_of_dvd hg1 (Nat.mem_divisors.mp hz2).1).trans hg_le_M2⟩
              have hg_X3 : g ≤ X3 := hg_le_M2.trans (h2q_lt_T.le.trans (hT_le_Y.trans (hYX.trans hX0_X3)))
              have hUVz_Y : (U / z.1) * (V / z.2) ≤ Y :=
                (Nat.mul_le_mul (Nat.div_le_self U z.1) (Nat.div_le_self V z.2)).trans hUV_Y
              have hmuI := reduced_class_sieved_muTypeI_bound (X := X3) (M := M2) (b := b)
                (T := T) (U' := U / z.1) (V' := V / z.2) (Y := Y) (Z₀ := Z₀) (g := g)
                (Y' := Y_g) (s' := t_g) (B_ρ := tau g) (ε_plain := ε_plain)
                hl_X3 hM2_1 hcop_bM2 hT1 hZ1 (hTTZ_X.trans hX0_X3)
                ((Nat.div_le_self U z.1).trans (hU_le_Y.trans (hYX.trans hX0_X3)))
                ((Nat.div_le_self V z.2).trans (hV_le_Y.trans (hYX.trans hX0_X3)))
                (hYX.trans hX0_X3) hUVz_Y hg1 hg_X3 hYg1 hYg_le_tg htg_X3
                ρ'_g hBρ_nn hρ'g_sf hρ'g_bd hε_plain (hplain_divV_q z.2 hz2_I)
              have hprod1 : |(moebius z.1 : ℝ)| * |(moebius z.2 : ℝ)| ≤ 1 :=
                (mul_le_mul hm1 hm2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
              refine (mul_le_of_le_one_left (abs_nonneg _) hprod1).trans (hmuI.trans ?_)
              dsimp [B3]
              have ha1 : 6 * (tau g) ^ 2 * (2 : ℝ) ^ 20 * (((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) *
                  ε_plain * (Real.log (X3 : ℝ)) ^ 22 ≤
                  ((M2 : ℕ) : ℝ) ^ 2 * ((X3 : ℝ) * (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22)) := by
                have hrw : 6 * (tau g) ^ 2 * (2 : ℝ) ^ 20 * (((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) *
                    ε_plain * (Real.log (X3 : ℝ)) ^ 22 =
                    (tau g) ^ 2 * ((((t_g - Y_g : ℕ) : ℝ) / (M2 : ℝ)) *
                      (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22)) := by ring
                rw [hrw]
                exact mul_le_mul htg2_M2
                  (mul_le_mul_of_nonneg_right hdens_g_le (by positivity)) (by positivity) (by positivity)
              have ha2 : 192 * (tau g) ^ 2 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 7 ≤
                  ((M2 : ℕ) : ℝ) ^ 2 * (192 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
                have hrw : 192 * (tau g) ^ 2 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 7 =
                    (tau g) ^ 2 * (192 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 7) := by ring
                rw [hrw]
                exact mul_le_mul htg2_M2 (mul_le_mul_of_nonneg_left hL7_8 (by positivity))
                  (by positivity) (by positivity)
              linarith
            · rw [nsmul_eq_mul]
              have hc : (((g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2)).card : ℝ) ≤
                  ((M2 : ℕ) : ℝ) ^ 2 := by
                have h1 : (((g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2)).card : ℝ) ≤
                    ((g.divisors ×ˢ g.divisors).card : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
                have h2 : ((g.divisors ×ˢ g.divisors).card : ℝ) = (tau g) ^ 2 := by
                  simp only [card_product, Nat.cast_mul, tau, sq]
                exact (h1.trans_eq h2).trans htg2_M2
              have hB3_nn : 0 ≤ B3 := by dsimp [B3]; positivity
              exact (mul_le_mul_of_nonneg_right hc hB3_nn).trans_eq (by dsimp [B3]; ring)
          -- Combine `htail_g2` with `hS1_bd + hS2_bd + hS3_bd` to get `≤ B_sub`
          have hsiev_tot : |∑ m' ∈ P'_b, F_exp m' * sqZ m'| ≤
              ((M2 : ℕ) : ℝ) ^ 4 * (
                (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                224 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
            rw [hexp_b_split]
            have ht := (abs_add_le
              (-(∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) *
                  ((∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' * WeightedPan.low m' (Y / g₁)) -
                    main_const)) +
                (∑ g₁ ∈ g.divisors, (moebius g₁ : ℝ) * Real.log (g₁ : ℝ) *
                  (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                    ∑ d₁ ∈ Icc 1 (Y / g₁), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)))
              (∑ z ∈ (g.divisors ×ˢ g.divisors).filter (fun z => Nat.Coprime z.1 z.2),
                (moebius z.1 : ℝ) * (moebius z.2 : ℝ) *
                  (∑ m' ∈ P'_b, sqZ m' * boundedSqPresieve T ρ'_g m' *
                    muTypeI (U / z.1) (V / z.2) m' * (Real.log (g : ℝ) + Real.log (m' : ℝ))))).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le hS1_bd) hS2_bd)) hS3_bd)
            have hdist_123 :
                ((M2 : ℕ) : ℝ) ^ 4 * ((X3 : ℝ) * (ε_log + 3 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                  16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) +
                ((M2 : ℕ) : ℝ) ^ 4 * ((X3 : ℝ) * (1 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                  16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) +
                ((M2 : ℕ) : ℝ) ^ 4 * ((X3 : ℝ) * (6 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                  192 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) =
                ((M2 : ℕ) : ℝ) ^ 4 * (
                  (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                  224 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by ring
            linarith only [ht, hdist_123]
          have htri_b := abs_sub_le
            (∑ m' ∈ P'_b, F_exp m' * (if Squarefree m' then (1 : ℝ) else 0))
            (∑ m' ∈ P'_b, F_exp m' * sqZ m') 0
          rw [sub_zero, sub_zero] at htri_b
          refine htri_b.trans ((add_le_add htail_g2 hsiev_tot).trans ?_)
          dsimp only [B_sub, E_unit]
          have hf_nn : 0 ≤ ((M2 : ℕ) : ℝ) ^ 4 * (2 * BVCharacter.family M_top M2) :=
            mul_nonneg (by positivity) (mul_nonneg zero_le_two (BVCharacter.family_nonneg M_top M2))
          have hpp_nn : 0 ≤ ((M2 : ℕ) : ℝ) ^ 4 * ((2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ)) := by
            positivity
          have hz_nn : 0 ≤ ((M2 : ℕ) : ℝ) ^ 4 * ((2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274) := by
            positivity
          have hrem_nn : 0 ≤ ((M2 : ℕ) : ℝ) ^ 4 * (((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by
            positivity
          have hdist_E :
              4 * ((M2 : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 +
              ((M2 : ℕ) : ℝ) ^ 4 * (
                (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                224 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) +
              ((M2 : ℕ) : ℝ) ^ 4 * (2 * BVCharacter.family M_top M2) +
              ((M2 : ℕ) : ℝ) ^ 4 * ((2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ)) +
              6 * (((M2 : ℕ) : ℝ) ^ 4 * ((2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274)) +
              26 * (((M2 : ℕ) : ℝ) ^ 4 * (((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8)) =
              ((M2 : ℕ) : ℝ) ^ 4 * (
                2 * BVCharacter.family M_top M2 +
                (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) +
                10 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 +
                (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
                250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by ring
          linarith only [hf_nn, hpp_nn, hz_nn, hrem_nn, hdist_E]
        · rw [nsmul_eq_mul]
          have hBc_card : (B_c.card : ℝ) ≤ (M2 : ℕ) := by
            exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range M2)
          dsimp [B_sub, B_cls]
          calc (B_c.card : ℝ) * (((M2 : ℕ) : ℝ) ^ 4 * E_unit)
              ≤ (M2 : ℝ) * (((M2 : ℕ) : ℝ) ^ 4 * E_unit) :=
                mul_le_mul_of_nonneg_right hBc_card hB_sub_nn
            _ = ((M2 : ℕ) : ℝ) ^ 5 * E_unit := by ring
    · -- Case 3: `¬ Squarefree g` => empty filter `0`
      have hemp : (Ioc Y t).filter (fun m => Nat.ModEq M2 m c ∧ Squarefree m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro m _ ⟨hmod, hsf⟩
        have hmc_mod : m % M2 = c := by
          have h1 : m % M2 = c % M2 := hmod
          rwa [Nat.mod_eq_of_lt hc_lt] at h1
        have hg_dvd_m : g ∣ m := by
          rw [← Nat.div_add_mod m M2, hmc_mod]
          exact dvd_add (dvd_mul_of_dvd_left hg_M2 _) hg_c
        exact hsfg (hsf.squarefree_of_dvd hg_dvd_m)
      rw [hemp, sum_empty, abs_zero]
      exact hB_cls_nn
  · rw [nsmul_eq_mul]
    have hc_card : (((range M2).filter Odd).card : ℝ) ≤ (M2 : ℕ) := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range M2)
    exact (mul_le_mul_of_nonneg_right hc_card hB_cls_nn).trans_eq (by dsimp [B_cls, E_unit, M2, X3]; ring)


/-- Minor-arc square-root envelope collapse into `scale X₀ B` at `D₀ = 2 * B + 1100`. -/
theorem minor_typeI_sqrt_le_scale
    {X₀ M D_max q : ℕ} {B : ℝ}
    (hx1 : 1 ≤ X₀) (hl0 : 1 ≤ Real.log (X₀ : ℝ)) (hB : 0 < B)
    (hXM : X₀ ≤ M) (hM3X : M ≤ 3 * X₀)
    (hD_hi : (D_max : ℝ) ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ (2 * B + 1100))
    (hq_gt : (Real.log (M : ℝ)) ^ (2 * B + 1100) < (q : ℝ))
    (hq_hi : (q : ℝ) ≤ (M : ℝ) / (Real.log (M : ℝ)) ^ (2 * B + 1100)) :
    (Real.log (M : ℝ)) ^ 3 *
      Real.sqrt ((2 : ℝ) ^ 1028 * (H M) ^ 1025 *
        (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ))) ≤
      3 * (2 : ℝ) ^ 1030 * scale X₀ B := by
  let D₀ : ℝ := 2 * B + 1100
  let L_D : ℝ := (Real.log (M : ℝ)) ^ D₀
  have hX_pos : (0 : ℝ) < X₀ := by exact_mod_cast hx1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (hx1.trans hXM)
  have hlM_ge : Real.log (X₀ : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log hX_pos (by exact_mod_cast hXM)
  have hlM1 : 1 ≤ Real.log (M : ℝ) := hl0.trans hlM_ge
  have hlM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hLD_pos : 0 < L_D := Real.rpow_pos_of_pos hlM_pos D₀
  have hHM_le : H M ≤ 2 * Real.log (M : ℝ) := by unfold H; linarith
  have hsum3 : 4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ) ≤
      16 * ((M : ℝ) ^ 2 / L_D) := by
    have h1 : 4 * (M : ℝ) ^ 2 / q ≤ 4 * ((M : ℝ) ^ 2 / L_D) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) hLD_pos hq_gt.le) (by norm_num)
    have h2 : 8 * (D_max : ℝ) * (M : ℝ) ≤ 8 * ((M : ℝ) ^ 2 / L_D) := by
      have hm := mul_le_mul_of_nonneg_right hD_hi hM_pos.le
      have heq : ((M : ℝ) / L_D) * (M : ℝ) = (M : ℝ) ^ 2 / L_D := by ring
      dsimp [L_D, D₀] at hm heq ⊢
      rw [heq] at hm; linarith
    have h3 : 4 * (q : ℝ) * (M : ℝ) ≤ 4 * ((M : ℝ) ^ 2 / L_D) := by
      have hm := mul_le_mul_of_nonneg_right hq_hi hM_pos.le
      have heq : ((M : ℝ) / L_D) * (M : ℝ) = (M : ℝ) ^ 2 / L_D := by ring
      dsimp [L_D, D₀] at hm heq ⊢
      rw [heq] at hm; linarith
    linarith
  have hH_pow : (2 : ℝ) ^ 1028 * (H M) ^ 1025 ≤ (2 : ℝ) ^ 2053 * (Real.log (M : ℝ)) ^ 1026 := by
    have h1 : (H M) ^ 1025 ≤ (2 * Real.log (M : ℝ)) ^ 1025 :=
      pow_le_pow_left₀ (hpos M) hHM_le 1025
    have h2 : (Real.log (M : ℝ)) ^ 1025 ≤ (Real.log (M : ℝ)) ^ 1026 :=
      pow_le_pow_right₀ hlM1 (by decide)
    calc (2 : ℝ) ^ 1028 * (H M) ^ 1025
        ≤ (2 : ℝ) ^ 1028 * ((2 : ℝ) ^ 1025 * (Real.log (M : ℝ)) ^ 1025) := by
          rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ 2053 * (Real.log (M : ℝ)) ^ 1025 := by
          rw [← mul_assoc, ← pow_add]
      _ ≤ (2 : ℝ) ^ 2053 * (Real.log (M : ℝ)) ^ 1026 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hrad_le : (2 : ℝ) ^ 1028 * (H M) ^ 1025 *
      (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ)) ≤
      (((2 : ℝ) ^ 1030 * (Real.log (M : ℝ)) ^ 513) * ((M : ℝ) / (Real.log (M : ℝ)) ^ (B + 550))) ^ 2 := by
    have hden_sq : ((Real.log (M : ℝ)) ^ (B + 550)) ^ 2 = L_D := by
      rw [sq, ← Real.rpow_add hlM_pos]
      dsimp [L_D, D₀]; congr 1; ring
    have hrhs_eq : (((2 : ℝ) ^ 1030 * (Real.log (M : ℝ)) ^ 513) *
        ((M : ℝ) / (Real.log (M : ℝ)) ^ (B + 550))) ^ 2 =
        (2 : ℝ) ^ 2060 * (Real.log (M : ℝ)) ^ 1026 * ((M : ℝ) ^ 2 / L_D) := by
      rw [mul_pow, mul_pow, div_pow, hden_sq, ← pow_mul, ← pow_mul]
    rw [hrhs_eq]
    calc (2 : ℝ) ^ 1028 * (H M) ^ 1025 *
          (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ))
        ≤ ((2 : ℝ) ^ 2053 * (Real.log (M : ℝ)) ^ 1026) * (16 * ((M : ℝ) ^ 2 / L_D)) :=
          mul_le_mul hH_pow hsum3 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 2057 * (Real.log (M : ℝ)) ^ 1026 * ((M : ℝ) ^ 2 / L_D) := by
          have h16 : (2 : ℝ) ^ 2053 * 16 = (2 : ℝ) ^ 2057 := by norm_num
          rw [show ∀ (A L Q : ℝ), (A * L) * (16 * Q) = (A * 16) * L * Q from fun _ _ _ => by ring, h16]
      _ ≤ (2 : ℝ) ^ 2060 * (Real.log (M : ℝ)) ^ 1026 * ((M : ℝ) ^ 2 / L_D) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ 1028 * (H M) ^ 1025 *
      (4 * (M : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M : ℝ) + 4 * (q : ℝ) * (M : ℝ))) ≤
      ((2 : ℝ) ^ 1030 * (Real.log (M : ℝ)) ^ 513) * ((M : ℝ) / (Real.log (M : ℝ)) ^ (B + 550)) := by
    refine (Real.sqrt_le_sqrt hrad_le).trans_eq ?_
    exact Real.sqrt_sq (by positivity)
  have hcoll : (Real.log (M : ℝ)) ^ 516 / (Real.log (M : ℝ)) ^ (B + 550) ≤
      1 / (Real.log (M : ℝ)) ^ B := by
    have hsplit : (Real.log (M : ℝ)) ^ (B + 550) =
        (Real.log (M : ℝ)) ^ B * (Real.log (M : ℝ)) ^ (550 : ℕ) := by
      rw [← Real.rpow_natCast (Real.log (M : ℝ)) 550, ← Real.rpow_add hlM_pos]
      congr 1
    rw [hsplit]
    have h516_550 : (Real.log (M : ℝ)) ^ 516 ≤ (Real.log (M : ℝ)) ^ 550 :=
      pow_le_pow_right₀ hlM1 (by decide)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (Real.log (M : ℝ)) ^ 516 * (Real.log (M : ℝ)) ^ B
        ≤ (Real.log (M : ℝ)) ^ 550 * (Real.log (M : ℝ)) ^ B :=
          mul_le_mul_of_nonneg_right h516_550 (by positivity)
      _ = 1 * ((Real.log (M : ℝ)) ^ B * (Real.log (M : ℝ)) ^ 550) := by ring
  have hscM_X : scale M B ≤ 3 * scale X₀ B := by
    unfold scale
    have hM3R : (M : ℝ) ≤ 3 * (X₀ : ℝ) := by exact_mod_cast hM3X
    have hlB : (Real.log (X₀ : ℝ)) ^ B ≤ (Real.log (M : ℝ)) ^ B :=
      Real.rpow_le_rpow (by linarith) hlM_ge hB.le
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) hM3R (Real.rpow_pos_of_pos (by linarith) B) hlB
  calc (Real.log (M : ℝ)) ^ 3 * Real.sqrt _
      ≤ (Real.log (M : ℝ)) ^ 3 *
          (((2 : ℝ) ^ 1030 * (Real.log (M : ℝ)) ^ 513) * ((M : ℝ) / (Real.log (M : ℝ)) ^ (B + 550))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = (2 : ℝ) ^ 1030 * (M : ℝ) *
          ((Real.log (M : ℝ)) ^ 516 / (Real.log (M : ℝ)) ^ (B + 550)) := by ring
    _ ≤ (2 : ℝ) ^ 1030 * (M : ℝ) * (1 / (Real.log (M : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left hcoll (by positivity)
    _ = (2 : ℝ) ^ 1030 * scale M B := by unfold scale; ring
    _ ≤ (2 : ℝ) ^ 1030 * (3 * scale X₀ B) :=
        mul_le_mul_of_nonneg_left hscM_X (by positivity)
    _ = 3 * (2 : ℝ) ^ 1030 * scale X₀ B := by ring

/-- Complete unconditional ZFC proof of uniform full-circle exponential-sum cancellation
    for the odd-supported pre-sieved composite Goldbach sequence `f_R^{odd}` (`Paper 7`,
    Theorem 1.5(ii), lines 219 and 390):
    `sup_{α ∈ ℝ} ‖S_{f_R^{odd}}(α)‖ ≪_B X₀ / (log X₀)^B` uniformly across all `H ≤ X₀`
    with exact zero major-arc main term. -/
theorem unconditional_odd_presieved_composite_exp_sum_bound
    {δ α_U B : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X₀ : ℕ in atTop,
      ∀ (H : ℕ) (ρ₂ : ℕ → ℝ) (α : ℝ),
        H ≤ X₀ →
        ρ₂ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ₂ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X₀ δ), |ρ₂ u| ≤ 1) →
        let T := presieveCut X₀ δ
        let Y := asymYDeltaSq X₀ δ B
        let U := asymCutU X₀ α_U
        let V := asymCutVSq X₀ δ α_U B
        ‖∑ m ∈ (Icc 1 (X₀ + 2 * H)).filter (fun m => Odd m ∧ Squarefree m),
          ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) *
            phase ((m : ℝ) * α)‖ ≤
          K * scale X₀ B := by
  let η_R : ℝ := (1 / 2 - 2 * δ - α_U) / 2
  have hηR0 : 0 < η_R := by dsimp [η_R]; linarith
  let η₀ : ℝ := min (1 / 16) (η_R / 4)
  have hη₀ : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hη₀_16 : η₀ ≤ 1 / 16 := min_le_left _ _
  have hη₀_R : 4 * η₀ ≤ η_R := by have := min_le_right (1 / 16 : ℝ) (η_R / 4); linarith
  let η_inv : ℝ := min (δ / 4) (η₀ / 4)
  have hη_inv : 0 < η_inv := lt_min (by positivity) (by positivity)
  let D₀ : ℝ := 2 * B + 1100
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; linarith
  let b_bv : ℝ := B + 7 * D₀ + 50
  let A_inv : ℝ := B + 7 * D₀ + 50
  obtain ⟨B_bv, hB_bv, hbv⟩ := unconditional_full_bv (b := b_bv) (by dsimp [b_bv]; positivity)
  obtain ⟨N_bv, hN_bv⟩ := eventually_atTop.mp hbv
  obtain ⟨M_pl, hM_pl, hpl⟩ := Paper7KernelContinuum.plainInv_uniform_any_eta
    (η := η_inv) (A := A_inv) hη_inv (by dsimp [A_inv]; positivity)
  obtain ⟨M_log, hM_log, hlogI⟩ := Paper7KernelContinuum.logInv_uniform_any_eta
    (η := η_inv) (A := A_inv) hη_inv (by dsimp [A_inv]; positivity)
  let K_big : ℝ :=
    5 * (2 : ℝ) ^ 16 +
    (2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000) +
    2000 * (2 : ℝ) ^ 1030 + 100
  refine ⟨K_big, by dsimp [K_big]; positivity, ?_⟩
  have hT_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hZ_ge4 := ((tendsto_rpow_atTop hη₀).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  have hret_inv := ((tendsto_rpow_atTop (show (0 : ℝ) < η_inv / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (16 : ℝ))
  have hX16_ge := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (64 : ℝ))
  have hY_lo : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 / 2 - δ - η_R / 4) ≤ (asymYDeltaSq X δ B : ℝ) := by
    filter_upwards [margin (4 * (B + 450) + 270) (η_R / 4) (by positivity),
      ((tendsto_rpow_atTop (show 0 < 1 / 2 - δ - η_R / 4 by dsimp [η_R]; linarith)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ)),
      absorb B] with X hm hr4 hxB
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [hxB.2.1]
    have hq : 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (B + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      calc 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * (Real.log (X : ℝ)) ^ (4 * (B + 450) + 270)
          ≤ 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * (root X (η_R / 4) / 2) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = (X : ℝ) ^ (1 / 2 - δ) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * ((X : ℝ) ^ (η_R / 4) / 2) =
                (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * (X : ℝ) ^ (η_R / 4) by ring,
              ← Real.rpow_add hXp]; congr 1; ring
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (B + 450) + 270))
    have hr4' : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ - η_R / 4) := hr4
    unfold asymYDeltaSq asymYDelta yDeltaGen
    linarith
  have hV_lo : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) ≤ (asymCutVSq X δ α_U B : ℝ) := by
    filter_upwards [hY_lo, hU_ge2,
      ((tendsto_rpow_atTop (show 0 < η_R / 4 by positivity)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ)),
      ((tendsto_rpow_atTop (show 0 < 1 / 2 - δ - α_U - η_R / 2 by dsimp [η_R]; linarith)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ)),
      absorb B] with X hYlo hU2 hr2 hv2 _
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hU1 : 1 ≤ asymCutU X α_U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    unfold asymCutVSq asymCutV
    rw [max_eq_right hU1]
    change (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) ≤ ((asymYDeltaSq X δ B / asymCutU X α_U : ℕ) : ℝ)
    have h2 : 2 * (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) * (asymCutU X α_U : ℝ) ≤
        (asymYDeltaSq X δ B : ℝ) := by
      calc 2 * (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) * (asymCutU X α_U : ℝ)
          ≤ (X : ℝ) ^ (η_R / 4) * (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) * (X : ℝ) ^ α_U :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr2 (by positivity))
              (Nat.floor_le (by positivity)) (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1 / 2 - δ - η_R / 4) := by
            rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
        _ ≤ (asymYDeltaSq X δ B : ℝ) := hYlo
    have hdiv := Nat.div_add_mod (asymYDeltaSq X δ B) (asymCutU X α_U)
    have hmod : asymYDeltaSq X δ B % asymCutU X α_U < asymCutU X α_U := Nat.mod_lt _ hU1
    have hv2' : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) := hv2
    have hcast : (asymCutU X α_U : ℝ) * ((asymYDeltaSq X δ B / asymCutU X α_U : ℕ) : ℝ) +
        (asymCutU X α_U : ℝ) > (asymYDeltaSq X δ B : ℝ) := by
      have : asymCutU X α_U * (asymYDeltaSq X δ B / asymCutU X α_U) + asymCutU X α_U >
          asymYDeltaSq X δ B := by omega
      exact_mod_cast this
    have hU_pos : (0 : ℝ) < asymCutU X α_U := by exact_mod_cast hU1
    nlinarith only [h2, hv2', hcast, hU_pos]
  have hlog_ge4 := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (4 : ℝ)))
  filter_upwards [
    eventually_ge_atTop (max 64 N_bv),
    hpl, hlogI, hT_ge4, hU_ge2, hZ_ge4, hret_inv, hX16_ge, hY_lo, hV_lo, hlog_ge4,
    margin (B + 7 * D₀ + 30) (7 / 16 : ℝ) (by norm_num),
    margin (B + 7 * D₀ + 290) η₀ hη₀,
    margin (2 * D₀ + 5) (η_inv / 2) (by positivity),
    margin (2 * D₀ + 2 * b_bv + 20) (1 / 6 : ℝ) (by norm_num),
    absorb B]
    with X₀ hX₀_ge hpl_X hlog_X hT4 hU2 hZ4 hrinv16 hX12_64 hYlo hVlo hlog4
      hmarg_716 hmarg_Z hmarg_LD hmarg_bv hxB
      H_len ρ₂ α hHX₀ hρ1 hρ_sf hρ_bd
  dsimp only
  dsimp only [Function.comp_apply] at hT4 hU2 hZ4 hrinv16 hX12_64 hlog4
  have hX₀_64 : 64 ≤ X₀ := (le_max_left 64 N_bv).trans hX₀_ge
  have hX₀_bv : N_bv ≤ X₀ := (le_max_right 64 N_bv).trans hX₀_ge
  have hx1 : 1 ≤ X₀ := by omega
  have hX₀_pos : (0 : ℝ) < X₀ := by exact_mod_cast hx1
  have h1X₀ : (1 : ℝ) ≤ X₀ := by exact_mod_cast hx1
  have hl0 : 1 ≤ Real.log (X₀ : ℝ) := hxB.2.1
  have hlog0_pos : 0 < Real.log (X₀ : ℝ) := by linarith
  have hsc_nn : 0 ≤ scale X₀ B := by unfold scale; positivity
  have h2_1030_sc : 0 ≤ (2 : ℝ) ^ 1030 * scale X₀ B := mul_nonneg (by norm_num) hsc_nn
  let M_top : ℕ := X₀ + 2 * H_len
  let X3 : ℕ := 3 * X₀
  have hl_X3_nn : 0 ≤ Real.log (X3 : ℝ) := Real.log_natCast_nonneg X3
  have hXM : X₀ ≤ M_top := Nat.le_add_right X₀ (2 * H_len)
  have hM_le_X3 : M_top ≤ X3 := by dsimp [M_top, X3]; omega
  have hM3 : 3 ≤ M_top := by omega
  have hM_pos : (0 : ℝ) < M_top := by exact_mod_cast (show 0 < M_top by omega)
  have h1M : (1 : ℝ) ≤ M_top := by exact_mod_cast (show 1 ≤ M_top by omega)
  have hl3 : Real.log (X3 : ℝ) ≤ 2 * Real.log (X₀ : ℝ) := by
    have h3_sq : (X3 : ℝ) ≤ (X₀ : ℝ) ^ 2 := by
      have h3X : (3 : ℝ) ≤ X₀ := by exact_mod_cast (show 3 ≤ X₀ by omega)
      dsimp [X3]; push_cast; nlinarith only [h3X]
    calc Real.log (X3 : ℝ) ≤ Real.log ((X₀ : ℝ) ^ 2) :=
          Real.log_le_log (by dsimp [X3]; positivity) h3_sq
      _ = 2 * Real.log (X₀ : ℝ) := by rw [Real.log_pow]; ring
  have hlM_ge : Real.log (X₀ : ℝ) ≤ Real.log (M_top : ℝ) :=
    Real.log_le_log hX₀_pos (by exact_mod_cast hXM)
  have hlM1 : 1 ≤ Real.log (M_top : ℝ) := hl0.trans hlM_ge
  have hlM4 : (4 : ℝ) ≤ Real.log (M_top : ℝ) := hlog4.trans hlM_ge
  have hlM_pos : 0 < Real.log (M_top : ℝ) := by linarith
  have hlM_le : Real.log (M_top : ℝ) ≤ 2 * Real.log (X₀ : ℝ) :=
    (Real.log_le_log hM_pos (by exact_mod_cast hM_le_X3)).trans hl3
  let T := presieveCut X₀ δ
  let Y := asymYDeltaSq X₀ δ B
  let U := asymCutU X₀ α_U
  let V := asymCutVSq X₀ δ α_U B
  let Z₀ : ℕ := ⌊root X₀ η₀⌋₊
  have hT1 : 1 ≤ T := Nat.le_floor (by norm_num; linarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith)
  have hV1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ (V : ℝ) := (Real.one_le_rpow h1X₀ (by dsimp [η_R]; linarith)).trans hVlo
    exact_mod_cast this
  have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by dsimp [root]; norm_num; linarith)
  have hZ_lo : root X₀ η₀ / 2 ≤ (Z₀ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (root X₀ η₀)
    have hr4 : 4 ≤ root X₀ η₀ := hZ4
    linarith
  have hUV_Y : U * V ≤ Y := by
    unfold V asymCutVSq asymCutV; rw [max_eq_right hU1]; exact Nat.mul_div_le Y U
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_Y
  have hYr_le : (Y : ℝ) ≤ (X₀ : ℝ) ^ (1 / 2 - δ) :=
    (Nat.floor_le (by positivity)).trans
      (div_le_self (by positivity) (Real.one_le_rpow hl0 (by linarith)))
  have hYX : Y ≤ X₀ := by
    have : (Y : ℝ) ≤ (X₀ : ℝ) :=
      hYr_le.trans ((Real.rpow_le_rpow_of_exponent_le h1X₀ (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hZX : Z₀ ≤ X₀ := by
    have : (Z₀ : ℝ) ≤ (X₀ : ℝ) :=
      (Nat.floor_le (by unfold root; positivity)).trans
        ((show root X₀ η₀ ≤ (X₀ : ℝ) ^ (1 : ℝ) by
            unfold root; exact Real.rpow_le_rpow_of_exponent_le h1X₀ (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hTT_pow : ((T * T : ℕ) : ℝ) ≤ (X₀ : ℝ) ^ δ := by
    push_cast
    calc (T : ℝ) * (T : ℝ) ≤ (X₀ : ℝ) ^ (δ / 2) * (X₀ : ℝ) ^ (δ / 2) :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (by positivity) (by positivity)
      _ = (X₀ : ℝ) ^ δ := by rw [← Real.rpow_add hX₀_pos]; congr 1; ring
  have hTTZ_pow : ((T * T * Z₀ : ℕ) : ℝ) ≤ (X₀ : ℝ) ^ (δ + η₀) := by
    rw [Nat.cast_mul]
    calc ((T * T : ℕ) : ℝ) * (Z₀ : ℝ) ≤ (X₀ : ℝ) ^ δ * (X₀ : ℝ) ^ η₀ :=
          mul_le_mul hTT_pow (Nat.floor_le (by unfold root; positivity)) (by positivity) (by positivity)
      _ = (X₀ : ℝ) ^ (δ + η₀) := (Real.rpow_add hX₀_pos _ _).symm
  have hTTZ_X : T * T * Z₀ ≤ X₀ := by
    have : ((T * T * Z₀ : ℕ) : ℝ) ≤ (X₀ : ℝ) :=
      hTTZ_pow.trans ((Real.rpow_le_rpow_of_exponent_le h1X₀ (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  have hT_le_Y : T ≤ Y := by
    have hTr : (T : ℝ) ≤ (Y : ℝ) :=
      (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le h1X₀ (by dsimp [η_R]; linarith)).trans hYlo)
    exact_mod_cast hTr
  -- Split `Icc 1 M_top = Icc 1 Y ∪ Ioc Y M_top`
  have hYM : Y ≤ M_top := hYX.trans hXM
  have hdom_split : (Icc 1 M_top).filter (fun m => Odd m ∧ Squarefree m) =
      (Icc 1 Y).filter (fun m => Odd m ∧ Squarefree m) ∪
      (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m) := by
    ext m; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ho⟩
      by_cases hmY : m ≤ Y
      · exact Or.inl ⟨⟨h1, hmY⟩, ho⟩
      · exact Or.inr ⟨⟨not_le.mp hmY, h2⟩, ho⟩
    · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩)
      · exact ⟨⟨h1, h2.trans hYM⟩, ho⟩
      · exact ⟨⟨by omega, h2⟩, ho⟩
  have hdom_disj : Disjoint
      ((Icc 1 Y).filter (fun m => Odd m ∧ Squarefree m))
      ((Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m)) := by
    rw [disjoint_left]; intro m h1 h2
    have := (mem_Icc.mp (mem_filter.mp h1).1).2
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1
    omega
  rw [hdom_split, sum_union hdom_disj]
  -- Part A: Short prefix `m ≤ Y` (`≤ 5 * 2^16 * scale X₀ B`)
  have hshort_bd : ‖∑ m ∈ (Icc 1 Y).filter (fun m => Odd m ∧ Squarefree m),
      ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
      5 * (2 : ℝ) ^ 16 * scale X₀ B := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ m ∈ (Icc 1 Y).filter (fun m => Odd m ∧ Squarefree m),
        ‖((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
          5 * Real.log (X₀ : ℝ) * (tau m) ^ 4 := by
      intro m hm
      obtain ⟨hm1, hmY⟩ := mem_Icc.mp (mem_filter.mp hm).1
      rw [norm_mul, ReflectionWave.modulus, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hW_bd : |boundedSqPresieve T ρ₂ m| ≤ (tau m) ^ 2 := by
        unfold boundedSqPresieve; rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : |∑ u ∈ m.divisors.filter (fun u => u ≤ T), ρ₂ u| ≤ tau m := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs (∑ u ∈ _, ρ₂ u)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hK := K_UVY_abs_le_tau_sq hl0 hm1 (hmY.trans hYX) (U := U) (V := V) (Y := Y)
      calc |boundedSqPresieve T ρ₂ m| * |K_UVY U V Y m|
          ≤ (tau m) ^ 2 * (5 * (tau m) ^ 2 * Real.log (X₀ : ℝ)) :=
            mul_le_mul hW_bd hK (abs_nonneg _) (sq_nonneg _)
        _ = 5 * Real.log (X₀ : ℝ) * (tau m) ^ 4 := by ring
    have hHY : H Y ≤ 2 * Real.log (X₀ : ℝ) := (hmono hYX).trans (by unfold H; linarith)
    calc (∑ m ∈ (Icc 1 Y).filter (fun m => Odd m ∧ Squarefree m), _)
        ≤ ∑ m ∈ Icc 1 Y, 5 * Real.log (X₀ : ℝ) * (tau m) ^ 4 :=
          (sum_le_sum hpt).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
              mul_nonneg (by positivity) (pow_nonneg (tau_nonneg m) 4))
      _ = 5 * Real.log (X₀ : ℝ) * ∑ m ∈ Icc 1 Y, (tau m) ^ 4 := (mul_sum _ _ _).symm
      _ ≤ 5 * Real.log (X₀ : ℝ) * ((Y : ℝ) * (2 * Real.log (X₀ : ℝ)) ^ 16) :=
          mul_le_mul_of_nonneg_left
            ((tau_pow_sum 4 Y).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos Y) hHY 16) (Nat.cast_nonneg Y)))
            (by positivity)
      _ = 5 * (2 : ℝ) ^ 16 * ((Y : ℝ) * (Real.log (X₀ : ℝ)) ^ 17) := by ring
      _ ≤ 5 * (2 : ℝ) ^ 16 * scale X₀ B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold scale; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog0_pos B)]
          have hY_916 : (Y : ℝ) ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) :=
            hYr_le.trans (Real.rpow_le_rpow_of_exponent_le h1X₀ (by linarith))
          have hL_pow : (Real.log (X₀ : ℝ)) ^ 17 * (Real.log (X₀ : ℝ)) ^ B ≤
              (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) := by
            rw [← Real.rpow_natCast (Real.log (X₀ : ℝ)) 17, ← Real.rpow_add hlog0_pos]
            exact Real.rpow_le_rpow_of_exponent_le hl0 (by dsimp [D₀]; push_cast; linarith)
          calc (Y : ℝ) * (Real.log (X₀ : ℝ)) ^ 17 * (Real.log (X₀ : ℝ)) ^ B
              ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * ((Real.log (X₀ : ℝ)) ^ 17 * (Real.log (X₀ : ℝ)) ^ B) := by
                have := mul_le_mul_of_nonneg_right hY_916
                  (mul_nonneg (pow_nonneg hlog0_pos.le 17) (Real.rpow_pos_of_pos hlog0_pos B).le)
                linarith
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) :=
                mul_le_mul_of_nonneg_left hL_pow (by positivity)
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * (root X₀ (7 / 16) / 2) :=
                mul_le_mul_of_nonneg_left hmarg_716 (by positivity)
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * root X₀ (7 / 16) :=
                mul_le_mul_of_nonneg_left (div_le_self (by unfold root; positivity) one_le_two) (by positivity)
            _ = (X₀ : ℝ) := by
                unfold root; rw [← Real.rpow_add hX₀_pos, show (9 / 16 : ℝ) + 7 / 16 = 1 by norm_num, Real.rpow_one]
  -- Part B: Long range `m ∈ Ioc Y M_top` via Dirichlet rational approximation at `Q_dir := ⌊M_top / (2 * L_D)⌋₊`
  let L_D : ℝ := (Real.log (M_top : ℝ)) ^ D₀
  have hLD_pos : 0 < L_D := Real.rpow_pos_of_pos hlM_pos D₀
  have hLD_ge1 : 1 ≤ L_D := Real.one_le_rpow hlM1 hD₀_pos.le
  have hLD_le_2L0 : L_D ≤ (2 : ℝ) ^ D₀ * (Real.log (X₀ : ℝ)) ^ D₀ :=
    (Real.rpow_le_rpow hlM_pos.le hlM_le hD₀_pos.le).trans_eq (Real.mul_rpow zero_le_two hlog0_pos.le)
  have hlM_le_sq : Real.log (M_top : ℝ) ≤ (Real.log (X₀ : ℝ)) ^ 2 := by
    nlinarith only [hlM_le, hlog4]
  have hLD_le_sqpow : L_D ≤ (Real.log (X₀ : ℝ)) ^ (2 * D₀) := by
    calc L_D ≤ ((Real.log (X₀ : ℝ)) ^ 2) ^ D₀ := Real.rpow_le_rpow hlM_pos.le hlM_le_sq hD₀_pos.le
      _ = (Real.log (X₀ : ℝ)) ^ (2 * D₀) := by rw [← Real.rpow_two, ← Real.rpow_mul hlog0_pos.le]
  -- Key polylog-vs-power bound: `4 * L_D ≤ root X₀ (η_inv / 2)`
  have h4LD_le_eta : 4 * L_D ≤ root X₀ (η_inv / 2) := by
    calc 4 * L_D ≤ Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ (2 * D₀) :=
          mul_le_mul hlog4 hLD_le_sqpow hLD_pos.le hlog0_pos.le
      _ = (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 1) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X₀ : ℝ))]
          rw [← Real.rpow_add hlog0_pos, add_comm]
      _ ≤ (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 5) := Real.rpow_le_rpow_of_exponent_le hl0 (by linarith)
      _ ≤ root X₀ (η_inv / 2) / 2 := hmarg_LD
      _ ≤ root X₀ (η_inv / 2) := div_le_self (by unfold root; positivity) one_le_two
  have h4LD_le_16 : 4 * L_D ≤ (X₀ : ℝ) ^ (1 / 6 : ℝ) := by
    calc 4 * L_D ≤ (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 1) := by
          calc 4 * L_D ≤ Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ (2 * D₀) :=
                mul_le_mul hlog4 hLD_le_sqpow hLD_pos.le hlog0_pos.le
            _ = (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 1) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X₀ : ℝ))]
                rw [← Real.rpow_add hlog0_pos, add_comm]
      _ ≤ (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 2 * b_bv + 20) :=
          Real.rpow_le_rpow_of_exponent_le hl0 (by dsimp [b_bv]; linarith)
      _ ≤ root X₀ (1 / 6) / 2 := hmarg_bv
      _ ≤ (X₀ : ℝ) ^ (1 / 6 : ℝ) := by unfold root; exact div_le_self (by positivity) one_le_two
  let Q_dir : ℕ := ⌊(M_top : ℝ) / (2 * L_D)⌋₊
  have hQ_hi : (Q_dir : ℝ) ≤ (M_top : ℝ) / (2 * L_D) := Nat.floor_le (by positivity)
  have hQ_hi_LD : (Q_dir : ℝ) ≤ (M_top : ℝ) / L_D :=
    hQ_hi.trans (div_le_div_of_nonneg_left hM_pos.le hLD_pos (by linarith))
  have hQ_QM : Q_dir ≤ M_top := by
    have : (Q_dir : ℝ) ≤ (M_top : ℝ) := hQ_hi_LD.trans (div_le_self hM_pos.le hLD_ge1)
    exact_mod_cast this
  have hQ_lo : (M_top : ℝ) / (4 * L_D) ≤ (Q_dir : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((M_top : ℝ) / (2 * L_D))
    change (M_top : ℝ) / (2 * L_D) < (Q_dir : ℝ) + 1 at hfl
    have hge4 : (4 : ℝ) ≤ (M_top : ℝ) / (2 * L_D) := by
      rw [le_div_iff₀ (by positivity)]
      have hX_split : (X₀ : ℝ) = (X₀ : ℝ) ^ (5 / 6 : ℝ) * (X₀ : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hX₀_pos]; norm_num
      have h56 : (16 : ℝ) ≤ (X₀ : ℝ) ^ (5 / 6 : ℝ) := by
        have h12 : (64 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 12 : ℝ) := hX12_64
        calc (16 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 12 : ℝ) := by linarith
          _ ≤ (X₀ : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num)
      calc 4 * (2 * L_D) = 2 * (4 * L_D) := by ring
        _ ≤ 2 * (X₀ : ℝ) ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left h4LD_le_16 zero_le_two
        _ ≤ (X₀ : ℝ) ^ (5 / 6 : ℝ) * (X₀ : ℝ) ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (X₀ : ℝ) := hX_split.symm
        _ ≤ (M_top : ℝ) := by exact_mod_cast hXM
    have hhalf : (M_top : ℝ) / (2 * L_D) = 2 * ((M_top : ℝ) / (4 * L_D)) := by ring
    linarith only [hfl, hge4, hhalf]
  have hQ_from_56 : (M_top : ℝ) ^ (5 / 6 : ℝ) ≤ (Q_dir : ℝ) := by
    refine le_trans ?_ hQ_lo
    rw [le_div_iff₀ (by positivity)]
    have h4LD_M16 : 4 * L_D ≤ (M_top : ℝ) ^ (1 / 6 : ℝ) :=
      h4LD_le_16.trans (Real.rpow_le_rpow hX₀_pos.le (by exact_mod_cast hXM) (by norm_num))
    calc (M_top : ℝ) ^ (5 / 6 : ℝ) * (4 * L_D)
        ≤ (M_top : ℝ) ^ (5 / 6 : ℝ) * (M_top : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left h4LD_M16 (by positivity)
      _ = (M_top : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
  have hQ_dir1 : 1 ≤ Q_dir := by
    have : (1 : ℝ) ≤ (Q_dir : ℝ) := (Real.one_le_rpow h1M (by norm_num)).trans hQ_from_56
    exact_mod_cast this
  obtain ⟨q, a, hq1, hqQ, hcop, happrox⟩ := dirichlet_approx α hQ_dir1
  have hlong_bd : ‖∑ m ∈ (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m),
      ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
      ((2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000) +
        2000 * (2 : ℝ) ^ 1030 + 100) * scale X₀ B := by
    by_cases hmaj : (q : ℝ) ≤ L_D
    · -- Case I: Major arc `1 ≤ q ≤ L_D`
      let β : ℝ := α - (a : ℝ) / q
      let c_rat (m : ℕ) : ℂ :=
        if Y < m ∧ Odd m ∧ Squarefree m then
          ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) *
            phase ((m : ℝ) * ((a : ℝ) / q))
        else 0
      have hlong_eq : (∑ m ∈ (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m),
          ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
          ∑ m ∈ Icc 1 M_top, c_rat m * phase ((m : ℝ) * β) := by
        dsimp [c_rat]
        simp_rw [ite_mul, zero_mul, ← sum_filter]
        have hdom_eq : (Icc 1 M_top).filter (fun m => Y < m ∧ Odd m ∧ Squarefree m) =
            (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m) := by
          ext m; simp only [mem_filter, mem_Icc, mem_Ioc]
          exact ⟨fun h => ⟨⟨h.2.1, h.1.2⟩, h.2.2⟩, fun h => ⟨⟨by omega, h.1.2⟩, h.1.1, h.2⟩⟩
        rw [hdom_eq]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_assoc, ReflectionWave.add]; congr 2; dsimp [β]; ring
      rw [hlong_eq]
      -- Check hypotheses of `major_rational_odd_presieved_ioc_bound`
      have h2q_lt_T : 2 * q < T := by
        have h1 : (2 * (q : ℝ)) + 1 < (X₀ : ℝ) ^ (δ / 2) := by
          have h2q_le : 2 * (q : ℝ) ≤ 4 * L_D := by linarith
          have heta_lt : root X₀ (η_inv / 2) + 1 < (X₀ : ℝ) ^ (δ / 2) := by
            have hrinv : (16 : ℝ) ≤ (X₀ : ℝ) ^ (η_inv / 2) := hrinv16
            have hprod : 2 * (X₀ : ℝ) ^ (η_inv / 2) ≤ (X₀ : ℝ) ^ (δ / 2) := by
              calc 2 * (X₀ : ℝ) ^ (η_inv / 2)
                  ≤ (X₀ : ℝ) ^ (η_inv / 2) * (X₀ : ℝ) ^ (η_inv / 2) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = (X₀ : ℝ) ^ η_inv := by rw [← Real.rpow_add hX₀_pos]; congr 1; ring
                _ ≤ (X₀ : ℝ) ^ (δ / 2) := Real.rpow_le_rpow_of_exponent_le h1X₀
                    (by have := min_le_left (δ / 4) (η₀ / 4); linarith)
            unfold root; linarith
          linarith [h4LD_le_eta]
        have hfl := Nat.lt_floor_add_one ((X₀ : ℝ) ^ (δ / 2))
        change (X₀ : ℝ) ^ (δ / 2) < (T : ℝ) + 1 at hfl
        have : (2 * (q : ℝ)) < (T : ℝ) := by linarith
        exact_mod_cast this
      -- Lower bounds `(Y / g₁) / R ≥ root X₀ η_inv` and `(V / z₂) / R₂ ≥ root X₀ η_inv`
      have hV_div_root : ∀ z₂ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 1 (T * T * Z₀),
          root X₀ η_inv ≤ (((V / z₂) / R : ℕ) : ℝ) := by
        intro z₂ hz₂ R hR
        obtain ⟨hz2_1, hz2_hi⟩ := mem_Icc.mp hz₂
        obtain ⟨hR1, hR_hi⟩ := mem_Icc.mp hR
        rw [Nat.div_div_eq_div_mul]
        have hden1 : 1 ≤ z₂ * R := Nat.mul_pos hz2_1 hR1
        have hzR_pow : ((z₂ * R : ℕ) : ℝ) ≤ (X₀ : ℝ) ^ (δ + η₀ + η_inv / 2) := by
          rw [Nat.cast_mul]
          have hz_le : (z₂ : ℝ) ≤ root X₀ (η_inv / 2) := by
            have : (z₂ : ℝ) ≤ 2 * L_D :=
              (by exact_mod_cast hz2_hi : (z₂ : ℝ) ≤ ((2 * q : ℕ) : ℝ)).trans (by push_cast; linarith)
            linarith [h4LD_le_eta]
          have hR_le : (R : ℝ) ≤ (X₀ : ℝ) ^ (δ + η₀) :=
            (by exact_mod_cast hR_hi : (R : ℝ) ≤ ((T * T * Z₀ : ℕ) : ℝ)).trans hTTZ_pow
          calc (z₂ : ℝ) * (R : ℝ) ≤ (X₀ : ℝ) ^ (η_inv / 2) * (X₀ : ℝ) ^ (δ + η₀) :=
                mul_le_mul hz_le hR_le (Nat.cast_nonneg R) (by positivity)
            _ = (X₀ : ℝ) ^ (δ + η₀ + η_inv / 2) := by rw [← Real.rpow_add hX₀_pos]; congr 1; ring
        have h2mul_V : 2 * root X₀ η_inv * ((z₂ * R : ℕ) : ℝ) ≤ (V : ℝ) := by
          have h2_le : (2 : ℝ) ≤ (X₀ : ℝ) ^ (η_inv / 2) := by linarith
          calc 2 * root X₀ η_inv * ((z₂ * R : ℕ) : ℝ)
              ≤ (X₀ : ℝ) ^ (η_inv / 2) * (X₀ : ℝ) ^ η_inv * (X₀ : ℝ) ^ (δ + η₀ + η_inv / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h2_le (by unfold root; positivity))
                  hzR_pow (Nat.cast_nonneg _) (by positivity)
            _ = (X₀ : ℝ) ^ (δ + η₀ + 2 * η_inv) := by
                rw [← Real.rpow_add hX₀_pos, ← Real.rpow_add hX₀_pos]; congr 1; ring
            _ ≤ (X₀ : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) :=
                Real.rpow_le_rpow_of_exponent_le h1X₀ (by
                  have h1 : η_inv ≤ η₀ / 4 := min_le_right _ _
                  have h2 : 2 * δ + α_U + 2 * η_R = 1 / 2 := by dsimp [η_R]; ring
                  linarith [hη₀_R])
            _ ≤ (V : ℝ) := hVlo
        have hdiv := Nat.div_add_mod V (z₂ * R)
        have hmod := Nat.mod_lt V hden1
        have hcast : ((z₂ * R : ℕ) : ℝ) * ((V / (z₂ * R) : ℕ) : ℝ) + ((z₂ * R : ℕ) : ℝ) > (V : ℝ) := by
          have : (z₂ * R) * (V / (z₂ * R)) + (z₂ * R) > V := by omega
          exact_mod_cast this
        have hr1 : (1 : ℝ) ≤ root X₀ η_inv := Real.one_le_rpow h1X₀ hη_inv.le
        have hden_pos : (0 : ℝ) < ((z₂ * R : ℕ) : ℝ) := by exact_mod_cast hden1
        nlinarith only [h2mul_V, hcast, hr1, hden_pos]
      have hY_div_root : ∀ g₁ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 1 (T * T * Z₀),
          root X₀ η_inv ≤ (((Y / g₁) / R : ℕ) : ℝ) := fun g₁ hg₁ R hR =>
        (hV_div_root g₁ hg₁ R hR).trans
          (by exact_mod_cast Nat.div_le_div_right (Nat.div_le_div_right hV_le_Y))
      have h2q_YTZ : 2 * q ≤ Y / (T * T * Z₀) := by
        have hTTZ1 : 1 ≤ T * T * Z₀ := Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1
        have h1 := hY_div_root (2 * q) (mem_Icc.mpr ⟨by omega, le_rfl⟩) (T * T * Z₀) (mem_Icc.mpr ⟨hTTZ1, le_rfl⟩)
        rw [Nat.div_div_eq_div_mul, mul_comm (2 * q)] at h1
        have hge1 : 1 ≤ Y / ((T * T * Z₀) * (2 * q)) := by
          have : (1 : ℝ) ≤ ((Y / ((T * T * Z₀) * (2 * q)) : ℕ) : ℝ) :=
            (Real.one_le_rpow h1X₀ hη_inv.le).trans h1
          exact_mod_cast this
        have hmul_le : ((T * T * Z₀) * (2 * q)) * 1 ≤ Y :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos hTTZ1 (by omega))).mp hge1 |> fun h => by rwa [mul_comm]
        exact (Nat.le_div_iff_mul_le hTTZ1).mpr (by linarith)
      let ε_log : ℝ := M_log / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)
      let ε_plain : ℝ := M_pl / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)
      have hε_log_nn : 0 ≤ ε_log := div_nonneg hM_log (by positivity)
      have hε_pl_nn : 0 ≤ ε_plain := div_nonneg hM_pl (by positivity)
      have hmod_pow4 : ∀ R ∈ Icc 1 (T * T * Z₀), R * (2 * q) ≤ X₀ ^ 4 := by
        intro R hR
        have h1 : R ≤ X₀ := (mem_Icc.mp hR).2.trans hTTZ_X
        have h2 : 2 * q ≤ X₀ := h2q_lt_T.le.trans (hT_le_Y.trans hYX)
        calc R * (2 * q) ≤ X₀ * X₀ := Nat.mul_le_mul h1 h2
          _ = X₀ ^ 2 := (sq X₀).symm
          _ ≤ X₀ ^ 4 := Nat.pow_le_pow_right hx1 (by decide)
      have hlogI_q : ∀ g₁ ∈ Icc 1 (2 * q),
          |logInv (2 * q) (Y / g₁) - ((2 * q : ℕ) : ℝ) / ((2 * q).totient : ℝ)| ≤ ε_log := by
        intro g₁ hg₁
        have h1_mod : 2 * q ≤ X₀ ^ 4 := by simpa using hmod_pow4 1 (mem_Icc.mpr ⟨le_rfl, Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1⟩)
        have hlo : root X₀ η_inv ≤ ((Y / g₁ : ℕ) : ℝ) := by
          simpa using hY_div_root g₁ hg₁ 1 (mem_Icc.mpr ⟨le_rfl, Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1⟩)
        exact hlog_X (2 * q) (Y / g₁) (by omega) h1_mod hlo ((Nat.div_le_self Y g₁).trans hYX)
      have hpl_le_eps : M_pl / (Real.log (X₀ : ℝ)) ^ (A_inv + 3) ≤ ε_plain :=
        div_le_div_of_nonneg_left hM_pl (Real.rpow_pos_of_pos hlog0_pos _)
          (Real.rpow_le_rpow_of_exponent_le hl0 (by linarith))
      have hplain_Y_q : ∀ g₁ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 2 (T * T * Z₀),
          ∀ u ∈ Icc ((Y / g₁) / R) (Y / g₁), |plainInv (R * (2 * q)) u| ≤ ε_plain := by
        intro g₁ hg₁ R hR u hu
        have hR1 : R ∈ Icc 1 (T * T * Z₀) := Icc_subset_Icc_left (by decide) hR
        obtain ⟨hu_lo, hu_hi⟩ := mem_Icc.mp hu
        exact (hpl_X (R * (2 * q)) u (Nat.mul_pos (mem_Icc.mp hR1).1 (by omega)) (hmod_pow4 R hR1)
          ((hY_div_root g₁ hg₁ R hR1).trans (by exact_mod_cast hu_lo))
          (hu_hi.trans ((Nat.div_le_self Y g₁).trans hYX))).trans hpl_le_eps
      have hplain_divY_q : ∀ g₁ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 1 (T * T * Z₀),
          ∀ R₁ ∈ R.divisors, |plainInv (R * (2 * q)) ((Y / g₁) / R₁)| ≤ ε_plain := by
        intro g₁ hg₁ R hR R₁ hR₁
        have hR1_pos := Nat.pos_of_mem_divisors hR₁
        have hR1_le : R₁ ≤ R := Nat.le_of_dvd (mem_Icc.mp hR).1 (Nat.mem_divisors.mp hR₁).1
        exact (hpl_X (R * (2 * q)) ((Y / g₁) / R₁) (Nat.mul_pos (mem_Icc.mp hR).1 (by omega)) (hmod_pow4 R hR)
          ((hY_div_root g₁ hg₁ R hR).trans (by exact_mod_cast Nat.div_le_div_left hR1_le hR1_pos))
          ((Nat.div_le_self _ _).trans ((Nat.div_le_self Y g₁).trans hYX))).trans hpl_le_eps
      have hplain_divV_q : ∀ z₂ ∈ Icc 1 (2 * q), ∀ R ∈ Icc 1 (T * T * Z₀),
          ∀ R₂ ∈ R.divisors, |plainInv (R * (2 * q)) ((V / z₂) / R₂)| ≤ ε_plain := by
        intro z₂ hz₂ R hR R₂ hR₂
        have hR2_pos := Nat.pos_of_mem_divisors hR₂
        have hR2_le : R₂ ≤ R := Nat.le_of_dvd (mem_Icc.mp hR).1 (Nat.mem_divisors.mp hR₂).1
        exact (hpl_X (R * (2 * q)) ((V / z₂) / R₂) (Nat.mul_pos (mem_Icc.mp hR).1 (by omega)) (hmod_pow4 R hR)
          ((hV_div_root z₂ hz₂ R hR).trans (by exact_mod_cast Nat.div_le_div_left hR2_le hR2_pos))
          ((Nat.div_le_self _ _).trans ((Nat.div_le_self V z₂).trans (hV_le_Y.trans hYX)))).trans hpl_le_eps
      let K_rat : ℝ := ((2 * q : ℕ) : ℝ) ^ 6 * (
        2 * BVCharacter.family M_top (2 * q) +
        (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) +
        10 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 +
        (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
        250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8)
      have hS5_nn : 0 ≤
          2 * BVCharacter.family M_top (2 * q) +
          (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) +
          10 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 +
          (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
          250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8 :=
        add_nonneg
          (add_nonneg
            (add_nonneg
              (add_nonneg
                (mul_nonneg zero_le_two (BVCharacter.family_nonneg M_top (2 * q)))
                (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one) hlM_pos.le))
              (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
                (pow_nonneg hl_X3_nn 274)))
            (mul_nonneg (Nat.cast_nonneg _)
              (add_nonneg hε_log_nn (mul_nonneg (mul_nonneg (by norm_num) hε_pl_nn) (pow_nonneg hl_X3_nn 22)))))
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hl_X3_nn 8))
      have hK_rat_nn : 0 ≤ K_rat := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6) hS5_nn
      have hrat_pref : ∀ t ≤ M_top, ‖∑ m ∈ Icc 1 t, c_rat m‖ ≤ K_rat := by
        intro t ht
        by_cases hYt : Y < t
        · have hdom_t : (∑ m ∈ Icc 1 t, c_rat m) =
              ∑ m ∈ (Ioc Y t).filter (fun m => Odd m ∧ Squarefree m),
                ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) *
                  phase ((m : ℝ) * ((a : ℝ) / q)) := by
            dsimp [c_rat]; rw [← sum_filter]; congr 1
            ext m; simp only [mem_filter, mem_Icc, mem_Ioc]
            exact ⟨fun h => ⟨⟨h.2.1, h.1.2⟩, h.2.2⟩, fun h => ⟨⟨by omega, h.1.2⟩, h.1.1, h.2⟩⟩
          rw [hdom_t]
          exact major_rational_odd_presieved_ioc_bound hx1 hl0 hXM hM_le_X3 hl3 hq1 h2q_lt_T hT_le_Y
            hZ1 hZX hTTZ_X hU1 hV1 hUV_Y hYX h2q_YTZ hYt ht ρ₂ hρ1 hρ_sf hρ_bd
            hε_log_nn hε_pl_nn hlogI_q hplain_Y_q hplain_divY_q hplain_divV_q
        · have h0 : (∑ m ∈ Icc 1 t, c_rat m) = 0 :=
            sum_eq_zero fun m hm => if_neg fun h => hYt (lt_of_lt_of_le h.1 (mem_Icc.mp hm).2)
          rw [h0, norm_zero]; exact hK_rat_nn
      have habel := abel_phase_sum c_rat M_top β hK_rat_nn hrat_pref
      have hβ_le : (M_top : ℝ) * |β| ≤ 4 * L_D := by
        have hqR_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        have h1 : |β| ≤ 1 / (Q_dir : ℝ) :=
          happrox.trans (one_div_le_one_div_of_le (by positivity)
            (le_mul_of_one_le_left (by positivity) hqR_ge1))
        calc (M_top : ℝ) * |β| ≤ (M_top : ℝ) * (1 / (Q_dir : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hM_pos.le
          _ ≤ (M_top : ℝ) * (1 / ((M_top : ℝ) / (4 * L_D))) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hQ_lo) hM_pos.le
          _ = 4 * L_D := by field_simp
      have hpi_le : 1 + 2 * Real.pi * (M_top : ℝ) * |β| ≤ 34 * L_D := by
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        have h1 : 2 * Real.pi * ((M_top : ℝ) * |β|) ≤ 2 * 4 * (4 * L_D) :=
          mul_le_mul (by linarith only [hpi4]) hβ_le (by positivity) (by norm_num)
        rw [mul_assoc (2 * Real.pi)]; linarith only [h1, hLD_ge1]
      refine (habel.trans (mul_le_mul_of_nonneg_left hpi_le hK_rat_nn)).trans ?_
      -- Collapse `K_rat * (34 * L_D)` into `((2 : ℝ)^(7 * D₀ + 310) * (B_bv + M_log + M_pl + 1000)) * scale X₀ B`
      have h2q6_LD : ((2 * q : ℕ) : ℝ) ^ 6 * (34 * L_D) ≤
          (2 : ℝ) ^ (7 * D₀ + 12) * (Real.log (X₀ : ℝ)) ^ (7 * D₀) := by
        have h2q_le : ((2 * q : ℕ) : ℝ) ≤ 2 * L_D := by push_cast; linarith
        have hpow6 : ((2 * q : ℕ) : ℝ) ^ 6 ≤ 64 * L_D ^ 6 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) h2q_le 6).trans_eq (by ring)
        have hLD7 : L_D ^ 6 * L_D ≤ (2 : ℝ) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ (7 * D₀) := by
          have h7 : L_D ^ 6 * L_D = (Real.log (M_top : ℝ)) ^ (7 * D₀) := by
            dsimp [L_D]
            rw [← Real.rpow_natCast (L_D) 6, ← Real.rpow_mul hlM_pos.le, ← Real.rpow_add hlM_pos]
            congr 1; push_cast; ring
          rw [h7]
          exact (Real.rpow_le_rpow hlM_pos.le hlM_le (by positivity)).trans_eq
            (Real.mul_rpow zero_le_two hlog0_pos.le)
        calc ((2 * q : ℕ) : ℝ) ^ 6 * (34 * L_D)
            ≤ (64 * L_D ^ 6) * (34 * L_D) :=
              mul_le_mul_of_nonneg_right hpow6 (by positivity)
          _ = 2176 * (L_D ^ 6 * L_D) := by ring
          _ ≤ (2 : ℝ) ^ 12 * ((2 : ℝ) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ (7 * D₀)) :=
              mul_le_mul (by norm_num) hLD7 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (7 * D₀ + 12) * (Real.log (X₀ : ℝ)) ^ (7 * D₀) := by
              rw [← Real.rpow_natCast (2 : ℝ) 12, ← mul_assoc, ← Real.rpow_add zero_lt_two]
              congr 2; push_cast; ring
      -- Bound each of the 5 inner summands of `K_rat` after multiplying by `(Real.log X₀)^(7 * D₀)`
      have hfam_bd : (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (2 * BVCharacter.family M_top (2 * q)) ≤
          6 * B_bv * scale X₀ B := by
        have h2q_bv : ((2 * q : ℕ) : ℝ) ≤ Real.sqrt (M_top : ℝ) / (Real.log (M_top : ℝ)) ^ (b_bv + 8) := by
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hlM_pos _)]
          have h1 : ((2 * q : ℕ) : ℝ) * (Real.log (M_top : ℝ)) ^ (b_bv + 8) ≤
              2 * (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 2 * b_bv + 16) := by
            have ha : ((2 * q : ℕ) : ℝ) ≤ 2 * (Real.log (X₀ : ℝ)) ^ (2 * D₀) :=
              (by push_cast; linarith : ((2 * q : ℕ) : ℝ) ≤ 2 * L_D).trans
                (mul_le_mul_of_nonneg_left hLD_le_sqpow zero_le_two)
            have hb : (Real.log (M_top : ℝ)) ^ (b_bv + 8) ≤ (Real.log (X₀ : ℝ)) ^ (2 * b_bv + 16) := by
              calc (Real.log (M_top : ℝ)) ^ (b_bv + 8)
                  ≤ ((Real.log (X₀ : ℝ)) ^ 2) ^ (b_bv + 8) :=
                    Real.rpow_le_rpow hlM_pos.le hlM_le_sq (by dsimp [b_bv]; positivity)
                _ = (Real.log (X₀ : ℝ)) ^ (2 * b_bv + 16) := by
                    rw [← Real.rpow_two, ← Real.rpow_mul hlog0_pos.le]; congr 1; ring
            calc ((2 * q : ℕ) : ℝ) * (Real.log (M_top : ℝ)) ^ (b_bv + 8)
                ≤ (2 * (Real.log (X₀ : ℝ)) ^ (2 * D₀)) * (Real.log (X₀ : ℝ)) ^ (2 * b_bv + 16) :=
                  mul_le_mul ha hb (by positivity) (by positivity)
              _ = 2 * (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 2 * b_bv + 16) := by
                  rw [mul_assoc, ← Real.rpow_add hlog0_pos]; congr 2; ring
          calc ((2 * q : ℕ) : ℝ) * (Real.log (M_top : ℝ)) ^ (b_bv + 8)
              ≤ 2 * (Real.log (X₀ : ℝ)) ^ (2 * D₀ + 2 * b_bv + 20) :=
                h1.trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hl0 (by linarith)) zero_le_two)
            _ ≤ 2 * (root X₀ (1 / 6) / 2) := mul_le_mul_of_nonneg_left hmarg_bv zero_le_two
            _ = (X₀ : ℝ) ^ (1 / 6 : ℝ) := by unfold root; ring
            _ ≤ (X₀ : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num)
            _ ≤ (M_top : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hX₀_pos.le (by exact_mod_cast hXM) (by norm_num)
            _ = Real.sqrt (M_top : ℝ) := (Real.sqrt_eq_rpow _).symm
        have hbv_sum := hN_bv M_top (hX₀_bv.trans hXM) (2 * q) h2q_bv
        have hfam_le : BVCharacter.family M_top (2 * q) ≤ B_bv * scale M_top b_bv :=
          (single_le_sum (fun r _ => BVCharacter.family_nonneg M_top r)
            (mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans hbv_sum
        calc (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (2 * BVCharacter.family M_top (2 * q))
            ≤ (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (2 * (B_bv * scale M_top b_bv)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfam_le zero_le_two) (by positivity)
          _ ≤ 6 * B_bv * scale X₀ B := by
              unfold scale
              have hM_3X : (M_top : ℝ) ≤ 3 * (X₀ : ℝ) := by exact_mod_cast hM_le_X3
              have hl_pow : (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀) ≤ (Real.log (M_top : ℝ)) ^ b_bv :=
                (Real.rpow_le_rpow hlog0_pos.le hlM_ge (by positivity)).trans
                  (Real.rpow_le_rpow_of_exponent_le hlM1 (by dsimp [b_bv]; linarith))
              have hdiv : (Real.log (X₀ : ℝ)) ^ (7 * D₀) * ((M_top : ℝ) / (Real.log (M_top : ℝ)) ^ b_bv) ≤
                  3 * (X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ B := by
                rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hlM_pos b_bv) (Real.rpow_pos_of_pos hlog0_pos B)]
                calc (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (M_top : ℝ) * (Real.log (X₀ : ℝ)) ^ B
                    = (M_top : ℝ) * ((Real.log (X₀ : ℝ)) ^ B * (Real.log (X₀ : ℝ)) ^ (7 * D₀)) := by ring
                  _ = (M_top : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀) := by rw [← Real.rpow_add hlog0_pos]
                  _ ≤ (3 * (X₀ : ℝ)) * (Real.log (M_top : ℝ)) ^ b_bv :=
                      mul_le_mul hM_3X hl_pow (by positivity) (by positivity)
              calc (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (2 * (B_bv * ((M_top : ℝ) / (Real.log (M_top : ℝ)) ^ b_bv)))
                  = 2 * B_bv * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * ((M_top : ℝ) / (Real.log (M_top : ℝ)) ^ b_bv)) := by ring
                _ ≤ 2 * B_bv * (3 * (X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ B) :=
                    mul_le_mul_of_nonneg_left hdiv (by positivity)
                _ = 6 * B_bv * ((X₀ : ℝ) / (Real.log (X₀ : ℝ)) ^ B) := by ring
      have hpp_maj_bd : (Real.log (X₀ : ℝ)) ^ (7 * D₀) * ((2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ)) ≤
          20 * scale X₀ B := by
        have hsq_M : (Nat.sqrt M_top : ℝ) ≤ 2 * (X₀ : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 : (Nat.sqrt M_top : ℝ) ≤ Real.sqrt (M_top : ℝ) :=
            Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le M_top)
          have hM_4X : (M_top : ℝ) ≤ 4 * (X₀ : ℝ) := by
            have h3X : (M_top : ℝ) ≤ 3 * (X₀ : ℝ) := by exact_mod_cast hM_le_X3
            linarith
          have h2 : Real.sqrt (M_top : ℝ) ≤ Real.sqrt (4 * (X₀ : ℝ)) := Real.sqrt_le_sqrt hM_4X
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
            Real.sqrt_eq_rpow (X₀ : ℝ)] at h2
          exact h1.trans h2
        have h1_916 : (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) ≤
            10 * (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) := by
          have h1_le : (1 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1X₀ (by norm_num)
          have h5_916 : (X₀ : ℝ) ^ (1 / 2 : ℝ) ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num)
          have ha : 2 * (Nat.sqrt M_top : ℝ) + 1 ≤ 5 * (X₀ : ℝ) ^ (9 / 16 : ℝ) := by linarith
          calc (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ)
              ≤ (5 * (X₀ : ℝ) ^ (9 / 16 : ℝ)) * (2 * Real.log (X₀ : ℝ)) :=
                mul_le_mul ha hlM_le hlM_pos.le (by positivity)
            _ = 10 * (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) := by ring
        have hcoll_916 : (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (7 * D₀ + 1) ≤ scale X₀ B := by
          unfold scale; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog0_pos B)]
          have hlp : (Real.log (X₀ : ℝ)) ^ (7 * D₀ + 1) * (Real.log (X₀ : ℝ)) ^ B ≤
              (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) := by
            rw [← Real.rpow_add hlog0_pos]
            exact Real.rpow_le_rpow_of_exponent_le hl0 (by linarith)
          calc (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (7 * D₀ + 1) * (Real.log (X₀ : ℝ)) ^ B
              = (X₀ : ℝ) ^ (9 / 16 : ℝ) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀ + 1) * (Real.log (X₀ : ℝ)) ^ B) := by ring
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) :=
                mul_le_mul_of_nonneg_left hlp (by positivity)
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * root X₀ (7 / 16) :=
                mul_le_mul_of_nonneg_left (hmarg_716.trans (div_le_self (by unfold root; positivity) one_le_two)) (by positivity)
            _ = (X₀ : ℝ) := by unfold root; rw [← Real.rpow_add hX₀_pos, show (9 / 16 : ℝ) + 7 / 16 = 1 by norm_num, Real.rpow_one]
        calc (Real.log (X₀ : ℝ)) ^ (7 * D₀) * ((2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ))
            ≤ (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (10 * (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_916 (by positivity)
          _ = 10 * ((X₀ : ℝ) ^ (9 / 16 : ℝ) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ (1 : ℝ))) := by
              rw [Real.rpow_one]; ring
          _ = 10 * ((X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (7 * D₀ + 1)) := by
              rw [← Real.rpow_add hlog0_pos]
          _ ≤ 20 * scale X₀ B := by linarith [hcoll_916, hsc_nn]
      have hZ_maj_bd : (Real.log (X₀ : ℝ)) ^ (7 * D₀) *
          (10 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274) ≤
          60 * (2 : ℝ) ^ 546 * scale X₀ B := by
        have hX3_Z : (X3 : ℝ) / (Z₀ : ℝ) ≤ 6 * (X₀ : ℝ) / root X₀ η₀ := by
          rw [div_le_div_iff₀ (by exact_mod_cast hZ1) (by unfold root; positivity)]
          have : (X3 : ℝ) = 3 * (X₀ : ℝ) := by dsimp [X3]; push_cast; ring
          rw [this]; nlinarith only [hZ_lo, hX₀_pos]
        have hl3_274 : (Real.log (X3 : ℝ)) ^ 274 ≤ (2 : ℝ) ^ 274 * (Real.log (X₀ : ℝ)) ^ 274 :=
          (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X3 by dsimp [X3]; omega))) hl3 274).trans_eq
            (mul_pow 2 _ 274)
        have hZ_coll : ((X₀ : ℝ) / root X₀ η₀) *
            ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 274) ≤ scale X₀ B := by
          unfold scale
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by unfold root; positivity) (Real.rpow_pos_of_pos hlog0_pos B)]
          have hlp : (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 274 * (Real.log (X₀ : ℝ)) ^ B ≤
              (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 290) := by
            rw [← Real.rpow_natCast (Real.log (X₀ : ℝ)) 274, ← Real.rpow_add hlog0_pos, ← Real.rpow_add hlog0_pos]
            exact Real.rpow_le_rpow_of_exponent_le hl0 (by push_cast; linarith)
          calc (X₀ : ℝ) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 274) * (Real.log (X₀ : ℝ)) ^ B
              = (X₀ : ℝ) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 274 * (Real.log (X₀ : ℝ)) ^ B) := by ring
            _ ≤ (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 290) := mul_le_mul_of_nonneg_left hlp hX₀_pos.le
            _ ≤ (X₀ : ℝ) * root X₀ η₀ := mul_le_mul_of_nonneg_left
                (hmarg_Z.trans (div_le_self (by unfold root; positivity) one_le_two)) hX₀_pos.le
        have hstep : (Real.log (X₀ : ℝ)) ^ (7 * D₀) *
            (10 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274) ≤
            60 * (2 : ℝ) ^ 546 * (((X₀ : ℝ) / root X₀ η₀) *
              ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 274)) := by
          have hm := mul_le_mul hX3_Z hl3_274 (pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X3 by dsimp [X3]; omega))) 274) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (10 * (2 : ℝ) ^ 272) by positivity)
          refine (le_of_eq (by ring)).trans (hm2.trans_eq ?_)
          have : (2 : ℝ) ^ 272 * (2 : ℝ) ^ 274 = (2 : ℝ) ^ 546 := by norm_num
          linear_combination 60 * (((X₀ : ℝ) / root X₀ η₀) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 274)) * this
        exact hstep.trans (mul_le_mul_of_nonneg_left hZ_coll (by positivity))
      have hinv_maj_bd : (Real.log (X₀ : ℝ)) ^ (7 * D₀) *
          ((X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22)) ≤
          30 * (2 : ℝ) ^ 42 * (M_log + M_pl) * scale X₀ B := by
        have hl3_22 : (Real.log (X3 : ℝ)) ^ 22 ≤ (2 : ℝ) ^ 22 * (Real.log (X₀ : ℝ)) ^ 22 :=
          (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X3 by dsimp [X3]; omega))) hl3 22).trans_eq
            (mul_pow 2 _ 22)
        have hlog_div : (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 22 /
            (Real.log (X₀ : ℝ)) ^ (A_inv + 2) ≤ 1 / (Real.log (X₀ : ℝ)) ^ B := by
          rw [← Real.rpow_natCast (Real.log (X₀ : ℝ)) 22, ← Real.rpow_add hlog0_pos,
            div_le_div_iff₀ (Real.rpow_pos_of_pos hlog0_pos _) (Real.rpow_pos_of_pos hlog0_pos B), one_mul,
            ← Real.rpow_add hlog0_pos]
          exact Real.rpow_le_rpow_of_exponent_le hl0 (by dsimp [A_inv]; push_cast; linarith)
        have h1_22 : (1 : ℝ) ≤ (Real.log (X₀ : ℝ)) ^ 22 := one_le_pow₀ hl0
        have heps_sum : ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22 ≤
            10 * (2 : ℝ) ^ 42 * (M_log + M_pl) * ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) := by
          dsimp [ε_log, ε_plain]
          have ha : M_log / (Real.log (X₀ : ℝ)) ^ (A_inv + 2) ≤
              M_log * ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hM_log h1_22) (by positivity)
          have hb : 10 * (2 : ℝ) ^ 20 * (M_pl / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) * (Real.log (X3 : ℝ)) ^ 22 ≤
              10 * (2 : ℝ) ^ 42 * M_pl * ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) := by
            have := mul_le_mul_of_nonneg_left hl3_22
              (show 0 ≤ 10 * (2 : ℝ) ^ 20 * (M_pl / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) by positivity)
            refine (le_of_eq (by ring)).trans (this.trans_eq ?_)
            have h2pow : (2 : ℝ) ^ 20 * (2 : ℝ) ^ 22 = (2 : ℝ) ^ 42 := by norm_num
            rw [show 10 * (2 : ℝ) ^ 20 * (M_pl / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) *
                ((2 : ℝ) ^ 22 * (Real.log (X₀ : ℝ)) ^ 22) =
                10 * ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 22) * M_pl *
                  ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) by ring, h2pow]
          have hc1 : (1 : ℝ) ≤ 10 * (2 : ℝ) ^ 42 := by norm_num
          have hnn_f : 0 ≤ (Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2) := by positivity
          have ha10 : M_log * ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) ≤
              10 * (2 : ℝ) ^ 42 * M_log * ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) := by
            rw [show 10 * (2 : ℝ) ^ 42 * M_log * ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) =
                (10 * (2 : ℝ) ^ 42) * (M_log * ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2))) by ring]
            exact le_mul_of_one_le_left (mul_nonneg hM_log hnn_f) hc1
          linarith only [ha, hb, ha10]
        have hX3_eq : (X3 : ℝ) = 3 * (X₀ : ℝ) := by dsimp [X3]; push_cast; ring
        calc (Real.log (X₀ : ℝ)) ^ (7 * D₀) *
              ((X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22))
            ≤ (Real.log (X₀ : ℝ)) ^ (7 * D₀) *
                ((3 * (X₀ : ℝ)) * (10 * (2 : ℝ) ^ 42 * (M_log + M_pl) *
                  ((Real.log (X₀ : ℝ)) ^ 22 / (Real.log (X₀ : ℝ)) ^ (A_inv + 2)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hX3_eq.le heps_sum (by positivity) (by positivity)) (by positivity)
          _ = 30 * (2 : ℝ) ^ 42 * (M_log + M_pl) * (X₀ : ℝ) *
                ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 22 /
                  (Real.log (X₀ : ℝ)) ^ (A_inv + 2)) := by ring
          _ ≤ 30 * (2 : ℝ) ^ 42 * (M_log + M_pl) * (X₀ : ℝ) * (1 / (Real.log (X₀ : ℝ)) ^ B) :=
              mul_le_mul_of_nonneg_left hlog_div (by positivity)
          _ = 30 * (2 : ℝ) ^ 42 * (M_log + M_pl) * scale X₀ B := by unfold scale; ring
      have hrem_maj_bd : (Real.log (X₀ : ℝ)) ^ (7 * D₀) *
          (250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) ≤
          250 * (2 : ℝ) ^ 8 * scale X₀ B := by
        have hTTZY_916 : ((T * T * Z₀ * Y : ℕ) : ℝ) ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) := by
          rw [Nat.cast_mul]
          calc ((T * T * Z₀ : ℕ) : ℝ) * (Y : ℝ)
              ≤ (X₀ : ℝ) ^ (δ + η₀) * (X₀ : ℝ) ^ (1 / 2 - δ) :=
                mul_le_mul hTTZ_pow hYr_le (Nat.cast_nonneg Y) (by positivity)
            _ = (X₀ : ℝ) ^ (1 / 2 + η₀) := by rw [← Real.rpow_add hX₀_pos]; congr 1; ring
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X₀ (by linarith [hη₀_16])
        have hl3_8 : (Real.log (X3 : ℝ)) ^ 8 ≤ (2 : ℝ) ^ 8 * (Real.log (X₀ : ℝ)) ^ 8 :=
          (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X3 by dsimp [X3]; omega))) hl3 8).trans_eq
            (mul_pow 2 _ 8)
        have hcoll : (X₀ : ℝ) ^ (9 / 16 : ℝ) *
            ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 8) ≤ scale X₀ B := by
          unfold scale; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog0_pos B)]
          have hlp : (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 8 * (Real.log (X₀ : ℝ)) ^ B ≤
              (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) := by
            rw [← Real.rpow_natCast (Real.log (X₀ : ℝ)) 8, ← Real.rpow_add hlog0_pos, ← Real.rpow_add hlog0_pos]
            exact Real.rpow_le_rpow_of_exponent_le hl0 (by push_cast; linarith)
          calc (X₀ : ℝ) ^ (9 / 16 : ℝ) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 8) * (Real.log (X₀ : ℝ)) ^ B
              = (X₀ : ℝ) ^ (9 / 16 : ℝ) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 8 * (Real.log (X₀ : ℝ)) ^ B) := by ring
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) :=
                mul_le_mul_of_nonneg_left hlp (by positivity)
            _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * root X₀ (7 / 16) :=
                mul_le_mul_of_nonneg_left (hmarg_716.trans (div_le_self (by unfold root; positivity) one_le_two)) (by positivity)
            _ = (X₀ : ℝ) := by unfold root; rw [← Real.rpow_add hX₀_pos, show (9 / 16 : ℝ) + 7 / 16 = 1 by norm_num, Real.rpow_one]
        have hm := mul_le_mul hTTZY_916 hl3_8
          (pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X3 by dsimp [X3]; omega))) 8) (by positivity)
        calc (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8)
            = 250 * (Real.log (X₀ : ℝ)) ^ (7 * D₀) * (((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8) := by ring
          _ ≤ 250 * (Real.log (X₀ : ℝ)) ^ (7 * D₀) * ((X₀ : ℝ) ^ (9 / 16 : ℝ) * ((2 : ℝ) ^ 8 * (Real.log (X₀ : ℝ)) ^ 8)) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = 250 * (2 : ℝ) ^ 8 * ((X₀ : ℝ) ^ (9 / 16 : ℝ) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * (Real.log (X₀ : ℝ)) ^ 8)) := by ring
          _ ≤ 250 * (2 : ℝ) ^ 8 * scale X₀ B := mul_le_mul_of_nonneg_left hcoll (by positivity)
      -- Assemble `K_rat * (34 * L_D)`
      have hKrat_tot : K_rat * (34 * L_D) ≤
          ((2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000)) * scale X₀ B := by
        let S5 : ℝ :=
          2 * BVCharacter.family M_top (2 * q) +
          (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) +
          10 * (2 : ℝ) ^ 272 * ((X3 : ℝ) / (Z₀ : ℝ)) * (Real.log (X3 : ℝ)) ^ 274 +
          (X3 : ℝ) * (ε_log + 10 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X3 : ℝ)) ^ 22) +
          250 * ((T * T * Z₀ * Y : ℕ) : ℝ) * (Real.log (X3 : ℝ)) ^ 8
        have hrew : K_rat * (34 * L_D) = (((2 * q : ℕ) : ℝ) ^ 6 * (34 * L_D)) * S5 := by
          dsimp [K_rat, S5]; ring
        rw [hrew]
        have hinner_nn : 0 ≤ S5 := hS5_nn
        have hsum5 : (Real.log (X₀ : ℝ)) ^ (7 * D₀) * S5 ≤
            (2 : ℝ) ^ 588 * (B_bv + M_log + M_pl + 1000) * scale X₀ B := by
          dsimp [S5]
          have hc1 : (6 : ℝ) ≤ (2 : ℝ) ^ 588 := by norm_num
          have hc2 : 30 * (2 : ℝ) ^ 42 ≤ (2 : ℝ) ^ 588 := by norm_num
          have hc3 : 20 + 60 * (2 : ℝ) ^ 546 + 250 * (2 : ℝ) ^ 8 ≤ 1000 * (2 : ℝ) ^ 588 := by norm_num
          have h1 : 6 * B_bv ≤ (2 : ℝ) ^ 588 * B_bv := mul_le_mul_of_nonneg_right hc1 hB_bv
          have h2 : 30 * (2 : ℝ) ^ 42 * (M_log + M_pl) ≤ (2 : ℝ) ^ 588 * (M_log + M_pl) :=
            mul_le_mul_of_nonneg_right hc2 (add_nonneg hM_log hM_pl)
          have h1_sc := mul_le_mul_of_nonneg_right h1 hsc_nn
          have h2_sc := mul_le_mul_of_nonneg_right h2 hsc_nn
          have hc3_sc := mul_le_mul_of_nonneg_right hc3 hsc_nn
          linarith only [hfam_bd, hpp_maj_bd, hZ_maj_bd, hinv_maj_bd, hrem_maj_bd, h1_sc, h2_sc, hc3_sc]
        calc (((2 * q : ℕ) : ℝ) ^ 6 * (34 * L_D)) * S5
            ≤ ((2 : ℝ) ^ (7 * D₀ + 12) * (Real.log (X₀ : ℝ)) ^ (7 * D₀)) * S5 :=
              mul_le_mul_of_nonneg_right h2q6_LD hinner_nn
          _ = (2 : ℝ) ^ (7 * D₀ + 12) * ((Real.log (X₀ : ℝ)) ^ (7 * D₀) * S5) := by ring
          _ ≤ (2 : ℝ) ^ (7 * D₀ + 12) * ((2 : ℝ) ^ 588 * (B_bv + M_log + M_pl + 1000) * scale X₀ B) :=
              mul_le_mul_of_nonneg_left hsum5 (Real.rpow_nonneg zero_le_two _)
          _ = ((2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000)) * scale X₀ B := by
              rw [← Real.rpow_natCast (2 : ℝ) 588, ← mul_assoc, ← mul_assoc,
                ← Real.rpow_add zero_lt_two]
              congr 3; push_cast; ring
      have hmin_nn : 0 ≤ (2000 * (2 : ℝ) ^ 1030 + 100) * scale X₀ B :=
        mul_nonneg (by norm_num) hsc_nn
      have hrhs_maj :
          ((2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000) +
            2000 * (2 : ℝ) ^ 1030 + 100) * scale X₀ B =
          ((2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000)) * scale X₀ B +
          (2000 * (2 : ℝ) ^ 1030 + 100) * scale X₀ B := by ring
      linarith only [hKrat_tot, hmin_nn, hrhs_maj]
    · -- Case II: Minor arc `L_D < q ≤ Q_dir`
      have hq_gt : L_D < (q : ℝ) := not_le.mp hmaj
      have hq_hi : (q : ℝ) ≤ (M_top : ℝ) / L_D :=
        (by exact_mod_cast hqQ : (q : ℝ) ≤ Q_dir).trans hQ_hi_LD
      -- Split `K_UVY U V Y m = vonMangoldt m - low m Y + muTypeI U V m * log m` on `Y < m`
      have hK_min_split :
          (∑ m ∈ (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m),
            ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
          (∑ m ∈ (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m),
            ((boundedSqPresieve T ρ₂ m * vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) +
          (∑ m ∈ Ioc Y M_top,
            ((((if Odd m then (1 : ℝ) else 0) * boundedSqPresieve T ρ₂ m *
                (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))) *
              (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α)) := by
        rw [sum_filter (s := Ioc Y M_top), sum_filter (s := Ioc Y M_top), ← sum_add_distrib]
        refine sum_congr rfl fun m hm => ?_
        have hYm : Y < m := (mem_Ioc.mp hm).1
        rw [K_UVY_gt_Y_eq hU_le_Y hV_le_Y hYm]
        by_cases hodd : Odd m <;> by_cases hsf : Squarefree m <;> simp [hodd, hsf] <;> push_cast <;> ring
      rw [hK_min_split]
      -- II.1: Minor-arc `vonMangoldt` piece via `U₀ := ⌊(M_top : ℝ)^(1/3)⌋₊`
      let U₀ : ℕ := ⌊(M_top : ℝ) ^ (1 / 3 : ℝ)⌋₊
      have hM13_ge16 : (16 : ℝ) ≤ (M_top : ℝ) ^ (1 / 3 : ℝ) := by
        have h12 : (64 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 12 : ℝ) := hX12_64
        calc (16 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 12 : ℝ) := by linarith
          _ ≤ (X₀ : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num)
          _ ≤ (M_top : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hX₀_pos.le (by exact_mod_cast hXM) (by norm_num)
      have hU₀_hi : (U₀ : ℝ) ≤ (M_top : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have hU₀_lo : (M_top : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (U₀ : ℝ) := by
        have hfl := (Nat.lt_floor_add_one ((M_top : ℝ) ^ (1 / 3 : ℝ))).le
        change (M_top : ℝ) ^ (1 / 3 : ℝ) ≤ (U₀ : ℝ) + 1 at hfl
        linarith
      have hU₀1 : 1 ≤ U₀ := by
        have : (1 : ℝ) ≤ (U₀ : ℝ) := by linarith
        exact_mod_cast this
      have hU₀2_R : ((U₀ * U₀ : ℕ) : ℝ) ≤ (M_top : ℝ) ^ (2 / 3 : ℝ) := by
        rw [Nat.cast_mul]
        calc (U₀ : ℝ) * (U₀ : ℝ) ≤ (M_top : ℝ) ^ (1 / 3 : ℝ) * (M_top : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul hU₀_hi hU₀_hi (Nat.cast_nonneg U₀) (by positivity)
          _ = (M_top : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
      have hU₀2_M : U₀ * U₀ ≤ M_top := by
        have : ((U₀ * U₀ : ℕ) : ℝ) ≤ (M_top : ℝ) :=
          hU₀2_R.trans ((Real.rpow_le_rpow_of_exponent_le h1M (by norm_num)).trans_eq (Real.rpow_one _))
        exact_mod_cast this
      have hMU₀_R : ((M_top / U₀ : ℕ) : ℝ) ≤ 2 * (M_top : ℝ) ^ (2 / 3 : ℝ) := by
        refine Nat.cast_div_le.trans ?_
        rw [div_le_iff₀ (by positivity)]
        have hsplit : (M_top : ℝ) = (M_top : ℝ) ^ (2 / 3 : ℝ) * (M_top : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hM_pos]; norm_num
        conv_lhs => rw [hsplit]
        calc (M_top : ℝ) ^ (2 / 3 : ℝ) * (M_top : ℝ) ^ (1 / 3 : ℝ)
            ≤ (M_top : ℝ) ^ (2 / 3 : ℝ) * (2 * (U₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * (M_top : ℝ) ^ (2 / 3 : ℝ) * (U₀ : ℝ) := by ring
      have hM23_16 : (16 : ℝ) ≤ (M_top : ℝ) ^ (2 / 3 : ℝ) :=
        hM13_ge16.trans (Real.rpow_le_rpow_of_exponent_le h1M (by norm_num))
      have h16_M23_Q : 16 * (M_top : ℝ) ^ (2 / 3 : ℝ) ≤ (Q_dir : ℝ) := by
        have h16_M16 : (16 : ℝ) ≤ (M_top : ℝ) ^ (1 / 6 : ℝ) := by
          calc (16 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 12 : ℝ) := by linarith [show (64 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 12 : ℝ) from hX12_64]
            _ ≤ (X₀ : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num)
            _ ≤ (M_top : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hX₀_pos.le (by exact_mod_cast hXM) (by norm_num)
        calc 16 * (M_top : ℝ) ^ (2 / 3 : ℝ)
            ≤ (M_top : ℝ) ^ (1 / 6 : ℝ) * (M_top : ℝ) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right h16_M16 (by positivity)
          _ = (M_top : ℝ) ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
          _ ≤ (Q_dir : ℝ) := hQ_from_56
      have hDQ_U2 : 4 * (U₀ * U₀) ≤ Q_dir := by
        have : 4 * ((U₀ * U₀ : ℕ) : ℝ) ≤ (Q_dir : ℝ) := by linarith
        exact_mod_cast this
      have hWU_Q : 4 * (M_top / U₀ + 1) ≤ Q_dir := by
        have : 4 * (((M_top / U₀ : ℕ) : ℝ) + 1) ≤ (Q_dir : ℝ) := by linarith
        exact_mod_cast this
      have hM23_over_LD : (M_top : ℝ) ^ (2 / 3 : ℝ) ≤ (M_top : ℝ) / L_D := by
        rw [le_div_iff₀ hLD_pos]
        have hLD_13 : L_D ≤ (M_top : ℝ) ^ (1 / 3 : ℝ) :=
          (by linarith : L_D ≤ 4 * L_D).trans
            ((h4LD_le_16.trans (Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num))).trans
              (Real.rpow_le_rpow hX₀_pos.le (by exact_mod_cast hXM) (by norm_num)))
        calc (M_top : ℝ) ^ (2 / 3 : ℝ) * L_D
            ≤ (M_top : ℝ) ^ (2 / 3 : ℝ) * (M_top : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hLD_13 (by positivity)
          _ = (M_top : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
      have hlog2_cnt : (Nat.log 2 M_top + 1 : ℝ) ≤ 3 * Real.log (M_top : ℝ) :=
        nat_log2_succ_le_three_log hlM1
      -- Bound `minor_vonMangoldt_Icc_bound` for any `t ≤ M_top`
      have hvm_pref : ∀ t ≤ M_top,
          ‖∑ n ∈ Icc 1 t, ((vonMangoldt n : ℝ) : ℂ) * phase ((n : ℝ) * α)‖ ≤
            150 * (2 : ℝ) ^ 1030 * scale X₀ B := by
        intro t ht
        refine (minor_vonMangoldt_Icc_bound hM3 hU₀1 hU₀2_M ht hq1 hqQ hQ_QM hDQ_U2 hWU_Q hcop happrox).trans ?_
        have h1 : (U₀ : ℝ) * Real.log (M_top : ℝ) ≤ (2 : ℝ) ^ 1030 * scale X₀ B := by
          have hU_916 : (U₀ : ℝ) * Real.log (M_top : ℝ) ≤ 6 * (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) := by
            have hU_3X : (U₀ : ℝ) ≤ 3 * (X₀ : ℝ) ^ (9 / 16 : ℝ) := by
              have hM_3X : (M_top : ℝ) ≤ 3 * (X₀ : ℝ) := by exact_mod_cast hM_le_X3
              calc (U₀ : ℝ) ≤ (M_top : ℝ) ^ (1 / 3 : ℝ) := hU₀_hi
                _ ≤ (3 * (X₀ : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hM_pos.le hM_3X (by norm_num)
                _ = (3 : ℝ) ^ (1 / 3 : ℝ) * (X₀ : ℝ) ^ (1 / 3 : ℝ) := Real.mul_rpow (by norm_num) hX₀_pos.le
                _ ≤ 3 * (X₀ : ℝ) ^ (9 / 16 : ℝ) := by
                    have h3 : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 3 :=
                      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 3)
                    exact mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num)) (by positivity) (by norm_num)
            calc (U₀ : ℝ) * Real.log (M_top : ℝ) ≤ (3 * (X₀ : ℝ) ^ (9 / 16 : ℝ)) * (2 * Real.log (X₀ : ℝ)) :=
                  mul_le_mul hU_3X hlM_le hlM_pos.le (by positivity)
              _ = 6 * (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) := by ring
          have hcoll : (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) ≤ scale X₀ B := by
            unfold scale; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog0_pos B)]
            have hlp : Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ B ≤ (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X₀ : ℝ))]
              rw [← Real.rpow_add hlog0_pos]
              exact Real.rpow_le_rpow_of_exponent_le hl0 (by dsimp [D₀]; linarith)
            calc (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ B
                = (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ B) := by ring
              _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) :=
                  mul_le_mul_of_nonneg_left hlp (by positivity)
              _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * root X₀ (7 / 16) :=
                  mul_le_mul_of_nonneg_left (hmarg_716.trans (div_le_self (by unfold root; positivity) one_le_two)) (by positivity)
              _ = (X₀ : ℝ) := by unfold root; rw [← Real.rpow_add hX₀_pos, show (9 / 16 : ℝ) + 7 / 16 = 1 by norm_num, Real.rpow_one]
          have hc6 : (6 : ℝ) ≤ (2 : ℝ) ^ 1030 := by norm_num
          have h6_coll := mul_le_mul_of_nonneg_left hcoll (by norm_num : (0 : ℝ) ≤ 6)
          have h6_sc := mul_le_mul_of_nonneg_right hc6 hsc_nn
          linarith only [hU_916, h6_coll, h6_sc]
        have h2_coll := minor_typeI_sqrt_le_scale hx1 hl0 hB hXM hM_le_X3
          (hU₀2_R.trans hM23_over_LD) hq_gt hq_hi
        have h2 : 14 * Real.log (M_top : ℝ) * (Nat.log 2 M_top + 1 : ℝ) *
            Real.sqrt ((2 : ℝ) ^ 1028 * (H M_top) ^ 1025 *
              (4 * (M_top : ℝ) ^ 2 / q + 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M_top : ℝ) + 4 * (q : ℝ) * (M_top : ℝ))) ≤
            126 * (2 : ℝ) ^ 1030 * scale X₀ B := by
          let Rad_U0 : ℝ := (2 : ℝ) ^ 1028 * (H M_top) ^ 1025 *
            (4 * (M_top : ℝ) ^ 2 / q + 8 * ((U₀ * U₀ : ℕ) : ℝ) * (M_top : ℝ) + 4 * (q : ℝ) * (M_top : ℝ))
          change 14 * Real.log (M_top : ℝ) * (Nat.log 2 M_top + 1 : ℝ) * Real.sqrt Rad_U0 ≤
            126 * (2 : ℝ) ^ 1030 * scale X₀ B
          have hlog3 : 14 * Real.log (M_top : ℝ) * (Nat.log 2 M_top + 1 : ℝ) ≤
              42 * (Real.log (M_top : ℝ)) ^ 3 := by
            have hL23 : (Real.log (M_top : ℝ)) ^ 2 ≤ (Real.log (M_top : ℝ)) ^ 3 :=
              pow_le_pow_right₀ hlM1 (by decide)
            nlinarith only [hlog2_cnt, hlM_pos, hL23]
          calc 14 * Real.log (M_top : ℝ) * (Nat.log 2 M_top + 1 : ℝ) * Real.sqrt Rad_U0
              ≤ (42 * (Real.log (M_top : ℝ)) ^ 3) * Real.sqrt Rad_U0 :=
                mul_le_mul_of_nonneg_right hlog3 (Real.sqrt_nonneg _)
            _ = 42 * ((Real.log (M_top : ℝ)) ^ 3 * Real.sqrt Rad_U0) := by ring
            _ ≤ 42 * (3 * (2 : ℝ) ^ 1030 * scale X₀ B) := mul_le_mul_of_nonneg_left h2_coll (by norm_num)
            _ = 126 * (2 : ℝ) ^ 1030 * scale X₀ B := by ring
        have h3 : Real.log (M_top : ℝ) * (Nat.log 2 M_top + 1 : ℝ) *
            Real.sqrt (32 * (M_top : ℝ) * (H M_top) ^ 4 *
              (2 * ((M_top / U₀ : ℕ) : ℝ) + 4 * (M_top : ℝ) / q +
                8 * ((M_top / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ))) ≤
            18 * (2 : ℝ) ^ 1030 * scale X₀ B := by
          let S4 : ℝ := 2 * ((M_top / U₀ : ℕ) : ℝ) + 4 * (M_top : ℝ) / q +
            8 * ((M_top / U₀ + 1 : ℕ) : ℝ) + 4 * (q : ℝ)
          have hMU1_le : ((M_top / U₀ + 1 : ℕ) : ℝ) ≤ 3 * ((M_top : ℝ) / L_D) := by
            rw [Nat.cast_add, Nat.cast_one]
            linarith [hMU₀_R, hM23_16, hM23_over_LD]
          have h4sum : S4 ≤ 36 * ((M_top : ℝ) / L_D) := by
            dsimp [S4]
            have ha : 2 * ((M_top / U₀ : ℕ) : ℝ) ≤ 4 * ((M_top : ℝ) / L_D) := by linarith [hMU₀_R, hM23_over_LD]
            have hb : 4 * (M_top : ℝ) / q ≤ 4 * ((M_top : ℝ) / L_D) := by
              rw [mul_div_assoc]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hM_pos.le hLD_pos hq_gt.le) (by norm_num)
            have hc : 8 * ((M_top / U₀ + 1 : ℕ) : ℝ) ≤ 24 * ((M_top : ℝ) / L_D) := by linarith
            have hd : 4 * (q : ℝ) ≤ 4 * ((M_top : ℝ) / L_D) := by linarith
            linarith
          have hHM_le : H M_top ≤ 2 * Real.log (M_top : ℝ) := by unfold H; linarith
          have hH4 : 32 * (H M_top) ^ 4 ≤ 512 * (Real.log (M_top : ℝ)) ^ 4 :=
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos M_top) hHM_le 4) (by norm_num)).trans_eq (by ring)
          have hden_sq : ((Real.log (M_top : ℝ)) ^ (B + 550)) ^ 2 = L_D := by
            rw [sq, ← Real.rpow_add hlM_pos]; dsimp [L_D, D₀]; congr 1; ring
          have hrad_II : 32 * (M_top : ℝ) * (H M_top) ^ 4 * S4 ≤
              (200 * (Real.log (M_top : ℝ)) ^ 2 * ((M_top : ℝ) / (Real.log (M_top : ℝ)) ^ (B + 550))) ^ 2 := by
            have hrhs : (200 * (Real.log (M_top : ℝ)) ^ 2 * ((M_top : ℝ) / (Real.log (M_top : ℝ)) ^ (B + 550))) ^ 2 =
                40000 * (Real.log (M_top : ℝ)) ^ 4 * ((M_top : ℝ) ^ 2 / L_D) := by
              rw [mul_pow, div_pow, hden_sq]; ring
            rw [hrhs]
            calc 32 * (M_top : ℝ) * (H M_top) ^ 4 * S4
                = (32 * (H M_top) ^ 4) * ((M_top : ℝ) * S4) := by ring
              _ ≤ (512 * (Real.log (M_top : ℝ)) ^ 4) * ((M_top : ℝ) * (36 * ((M_top : ℝ) / L_D))) :=
                  mul_le_mul hH4 (mul_le_mul_of_nonneg_left h4sum hM_pos.le) (by positivity) (by positivity)
              _ = 18432 * (Real.log (M_top : ℝ)) ^ 4 * ((M_top : ℝ) ^ 2 / L_D) := by ring
              _ ≤ 40000 * (Real.log (M_top : ℝ)) ^ 4 * ((M_top : ℝ) ^ 2 / L_D) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
          have hsq_II : Real.sqrt (32 * (M_top : ℝ) * (H M_top) ^ 4 * S4) ≤
              200 * (Real.log (M_top : ℝ)) ^ 2 * ((M_top : ℝ) / (Real.log (M_top : ℝ)) ^ (B + 550)) :=
            (Real.sqrt_le_sqrt hrad_II).trans_eq (Real.sqrt_sq (by positivity))
          have hcoll4 : (Real.log (M_top : ℝ)) ^ 4 / (Real.log (M_top : ℝ)) ^ (B + 550) ≤
              1 / (Real.log (M_top : ℝ)) ^ B := by
            rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlM_pos _) (Real.rpow_pos_of_pos hlM_pos B), one_mul,
              ← Real.rpow_natCast (Real.log (M_top : ℝ)) 4, ← Real.rpow_add hlM_pos]
            exact Real.rpow_le_rpow_of_exponent_le hlM1 (by push_cast; linarith)
          have hscM_X : scale M_top B ≤ 3 * scale X₀ B := by
            unfold scale; rw [← mul_div_assoc]
            exact div_le_div₀ (by positivity) (by exact_mod_cast hM_le_X3)
              (Real.rpow_pos_of_pos hlog0_pos B) (Real.rpow_le_rpow hlog0_pos.le hlM_ge hB.le)
          have hlog2_II : Real.log (M_top : ℝ) * (Nat.log 2 M_top + 1 : ℝ) ≤ 3 * (Real.log (M_top : ℝ)) ^ 2 := by
            nlinarith only [hlog2_cnt, hlM_pos]
          calc Real.log (M_top : ℝ) * (Nat.log 2 M_top + 1 : ℝ) * Real.sqrt _
              ≤ (3 * (Real.log (M_top : ℝ)) ^ 2) *
                  (200 * (Real.log (M_top : ℝ)) ^ 2 * ((M_top : ℝ) / (Real.log (M_top : ℝ)) ^ (B + 550))) :=
                mul_le_mul hlog2_II hsq_II (Real.sqrt_nonneg _) (by positivity)
            _ = 600 * (M_top : ℝ) * ((Real.log (M_top : ℝ)) ^ 4 / (Real.log (M_top : ℝ)) ^ (B + 550)) := by ring
            _ ≤ 600 * (M_top : ℝ) * (1 / (Real.log (M_top : ℝ)) ^ B) :=
                mul_le_mul_of_nonneg_left hcoll4 (by positivity)
            _ = 600 * scale M_top B := by unfold scale; ring
            _ ≤ 600 * (3 * scale X₀ B) := mul_le_mul_of_nonneg_left hscM_X (by norm_num)
            _ ≤ 18 * (2 : ℝ) ^ 1030 * scale X₀ B := by
                have hc_1800 := mul_le_mul_of_nonneg_right (show (1800 : ℝ) ≤ 18 * (2 : ℝ) ^ 1030 by norm_num) hsc_nn
                linarith only [hc_1800]
        linarith only [h1, h2, h3, h2_1030_sc]
      -- Compare `(Ioc Y M_top).filter (Odd ∧ Squarefree)` `vonMangoldt` sum with `Icc 1 M_top \ Icc 1 Y`
      have hvm_min_bd : ‖∑ m ∈ (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m),
          ((boundedSqPresieve T ρ₂ m * vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
          310 * (2 : ℝ) ^ 1030 * scale X₀ B := by
        have hY_ge2 : 2 ≤ Y := by
          have : (4 : ℝ) ≤ (Y : ℝ) :=
            (show (4 : ℝ) ≤ (X₀ : ℝ) ^ (δ / 2) from hT4).trans
              ((Real.rpow_le_rpow_of_exponent_le h1X₀ (by dsimp [η_R]; linarith)).trans hYlo)
          exact_mod_cast (show (2 : ℝ) ≤ Y by linarith)
        have hpt_W1 : ∀ m ∈ Ioc Y M_top, Squarefree m →
            Odd m ∧ boundedSqPresieve T ρ₂ m * vonMangoldt m = vonMangoldt m ∨ vonMangoldt m = 0 := by
          intro m hm hsf
          have hYm : Y < m := (mem_Ioc.mp hm).1
          by_cases hp : m.Prime
          · left
            have hm_odd : Odd m := hp.odd_of_ne_two (by omega)
            have hTm : T < m := lt_of_le_of_lt hT_le_Y hYm
            have hdiv1 : m.divisors.filter (fun u => u ≤ T) = {1} := by
              ext u; simp only [mem_filter, Nat.mem_divisors, mem_singleton]
              constructor
              · rintro ⟨⟨hdvd, _⟩, huT⟩
                rcases hp.eq_one_or_self_of_dvd u hdvd with rfl | rfl
                · rfl
                · omega
              · rintro rfl; exact ⟨⟨one_dvd m, hp.ne_zero⟩, hT1⟩
            refine ⟨hm_odd, ?_⟩
            unfold boundedSqPresieve
            rw [hdiv1, sum_singleton, hρ1, one_pow, one_mul]
          · right
            exact vonMangoldt_eq_zero_iff.mpr fun hpp =>
              hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf, hpp⟩)
        have hsf_eq : (∑ m ∈ (Ioc Y M_top).filter (fun m => Odd m ∧ Squarefree m),
            ((boundedSqPresieve T ρ₂ m * vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
            ∑ m ∈ (Ioc Y M_top).filter Squarefree,
              ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α) := by
          rw [sum_filter (s := Ioc Y M_top), sum_filter (s := Ioc Y M_top)]
          refine sum_congr rfl fun m hm => ?_
          by_cases hsf : Squarefree m
          · rcases hpt_W1 m hm hsf with ⟨hodd, hw1⟩ | hvm0
            · simp [hodd, hsf, hw1]
            · simp [hsf, hvm0]
          · simp [hsf]
        rw [hsf_eq]
        have hfull_split : (∑ m ∈ Ioc Y M_top, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
            (∑ m ∈ (Ioc Y M_top).filter Squarefree, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) +
            (∑ m ∈ (Ioc Y M_top).filter (fun m => ¬ Squarefree m),
              ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) :=
          (sum_filter_add_sum_filter_not (Ioc Y M_top) Squarefree _).symm
        have hIoc_diff : (∑ m ∈ Ioc Y M_top, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
            (∑ m ∈ Icc 1 M_top, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) -
            (∑ m ∈ Icc 1 Y, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) := by
          have hI : Icc 1 M_top = Icc 1 Y ∪ Ioc Y M_top := by
            ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
          have hdisj : Disjoint (Icc 1 Y) (Ioc Y M_top) := by
            rw [disjoint_left]; intro m h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
          rw [hI, sum_union hdisj]; ring
        have hpp_min : ‖∑ m ∈ (Ioc Y M_top).filter (fun m => ¬ Squarefree m),
            ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤ 10 * (2 : ℝ) ^ 1030 * scale X₀ B := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : (∑ m ∈ (Ioc Y M_top).filter (fun m => ¬ Squarefree m),
              ‖((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖) ≤
              (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) := by
            have hnorm_eq : ∀ m, ‖((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ = vonMangoldt m := fun m => by
              rw [norm_mul, ReflectionWave.modulus, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg vonMangoldt_nonneg]
            simp_rw [hnorm_eq]
            have hsub : (Ioc Y M_top).filter (fun m => ¬ Squarefree m) ⊆
                (Icc 1 M_top).filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m M_top)) := fun m hm => by
              obtain ⟨hIo, hnsf⟩ := mem_filter.mp hm
              obtain ⟨hYm, hmM⟩ := mem_Ioc.mp hIo
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hmM⟩, fun h => hnsf h.1⟩
            exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans
              (proper_prime_powers_and_factors_sum_le (by omega) hlM1)
          refine h1.trans ?_
          -- Reuse `(2 * Nat.sqrt M_top + 1) * log M_top ≤ 10 * X₀^(9/16) * log X₀ ≤ 10 * scale X₀ B`
          have hsq_M : (Nat.sqrt M_top : ℝ) ≤ 2 * (X₀ : ℝ) ^ (1 / 2 : ℝ) := by
            have ha : (Nat.sqrt M_top : ℝ) ≤ Real.sqrt (M_top : ℝ) :=
              Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le M_top)
            have hM_4X : (M_top : ℝ) ≤ 4 * (X₀ : ℝ) := by
              have h3X : (M_top : ℝ) ≤ 3 * (X₀ : ℝ) := by exact_mod_cast hM_le_X3
              linarith
            have hb : Real.sqrt (M_top : ℝ) ≤ Real.sqrt (4 * (X₀ : ℝ)) := Real.sqrt_le_sqrt hM_4X
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
              Real.sqrt_eq_rpow (X₀ : ℝ)] at hb
            exact ha.trans hb
          have h1_le : (1 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1X₀ (by norm_num)
          have h5_916 : (X₀ : ℝ) ^ (1 / 2 : ℝ) ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1X₀ (by norm_num)
          have h1_916 : (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ) ≤
              10 * ((X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ)) := by
            calc (2 * (Nat.sqrt M_top : ℝ) + 1) * Real.log (M_top : ℝ)
                ≤ (5 * (X₀ : ℝ) ^ (9 / 16 : ℝ)) * (2 * Real.log (X₀ : ℝ)) :=
                  mul_le_mul (by linarith) hlM_le hlM_pos.le (by positivity)
              _ = _ := by ring
          have hcoll : (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) ≤ scale X₀ B := by
            unfold scale; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog0_pos B)]
            have hlp : Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ B ≤ (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X₀ : ℝ))]
              rw [← Real.rpow_add hlog0_pos]
              exact Real.rpow_le_rpow_of_exponent_le hl0 (by dsimp [D₀]; linarith)
            calc (X₀ : ℝ) ^ (9 / 16 : ℝ) * Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ B
                = (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ B) := by ring
              _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 30) :=
                  mul_le_mul_of_nonneg_left hlp (by positivity)
              _ ≤ (X₀ : ℝ) ^ (9 / 16 : ℝ) * root X₀ (7 / 16) :=
                  mul_le_mul_of_nonneg_left (hmarg_716.trans (div_le_self (by unfold root; positivity) one_le_two)) (by positivity)
              _ = (X₀ : ℝ) := by unfold root; rw [← Real.rpow_add hX₀_pos, show (9 / 16 : ℝ) + 7 / 16 = 1 by norm_num, Real.rpow_one]
          have hc : (10 : ℝ) ≤ 10 * (2 : ℝ) ^ 1030 := by norm_num
          have h10_coll := mul_le_mul_of_nonneg_left hcoll (by norm_num : (0 : ℝ) ≤ 10)
          have hc_sc := mul_le_mul_of_nonneg_right hc hsc_nn
          linarith only [h1_916, h10_coll, hc_sc]
        have heq_sub : (∑ m ∈ (Ioc Y M_top).filter Squarefree, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
            ((∑ m ∈ Icc 1 M_top, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) -
              (∑ m ∈ Icc 1 Y, ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α))) -
            (∑ m ∈ (Ioc Y M_top).filter (fun m => ¬ Squarefree m),
              ((vonMangoldt m : ℝ) : ℂ) * phase ((m : ℝ) * α)) := by
          rw [← hIoc_diff, hfull_split]; ring
        rw [heq_sub]
        refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
        have hbM := hvm_pref M_top le_rfl
        have hbY := hvm_pref Y hYM
        linarith only [hbM, hbY, hpp_min]
      -- II.2: Replace `Squarefree m` on `Ioc Y M_top` by `sqZ m` via `fiber_high_sqfactor_tail_complex`
      let sqZ (m : ℕ) : ℝ := ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0
      let F_min (m : ℕ) : ℝ :=
        (if Odd m then (1 : ℝ) else 0) * boundedSqPresieve T ρ₂ m *
          (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))
      have hIoc_sub : Ioc Y M_top ⊆ Icc 1 M_top := fun m hm =>
        mem_Icc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega, (mem_Ioc.mp hm).2⟩
      have hFmin_bd : ∀ m ∈ Ioc Y M_top, |F_min m| ≤ 3 * (Real.log (M_top : ℝ)) ^ 2 * (tau m) ^ 4 := by
        intro m hm
        obtain ⟨hm1, hmM⟩ := mem_Icc.mp (hIoc_sub hm)
        dsimp [F_min]
        by_cases hodd : Odd m
        · rw [if_pos hodd, one_mul]
          have hb := presieved_typeI_rest_abs_le (T := T) (U' := U) (V' := V) (Y' := Y) (g := 1)
            hlM1 hYM le_rfl (by omega) hm1 hmM ρ₂ zero_le_one hρ_bd
          simpa only [Nat.cast_one, Real.log_one, zero_add, one_pow, mul_one] using hb
        · rw [if_neg hodd, zero_mul, zero_mul, abs_zero]
          exact mul_nonneg (by positivity) (pow_nonneg (tau_nonneg m) 4)
      have htail_min : ‖(∑ m ∈ Ioc Y M_top,
          ((F_min m * (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α)) -
          (∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α))‖ ≤
          36 * (2 : ℝ) ^ 546 * scale X₀ B := by
        have hdiff_eq : (∑ m ∈ Ioc Y M_top,
            ((F_min m * (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α)) -
            (∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
            ∑ m ∈ Ioc Y M_top,
              ((F_min m * ((if Squarefree m then (1 : ℝ) else 0) - sqZ m) : ℝ) : ℂ) *
                phase ((m : ℝ) * α) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun m _ => by push_cast; ring
        rw [hdiff_eq]
        have hf := fiber_high_sqfactor_tail_complex hlM1 hZ1 (hZX.trans hXM) le_rfl
          (by norm_num : (0 : ℝ) ≤ 3) (Ioc Y M_top) hIoc_sub F_min hFmin_bd
          (fun m => phase ((m : ℝ) * α)) (fun _ _ => (ReflectionWave.modulus _).le)
        refine hf.trans ?_
        have hMZ : (M_top : ℝ) / (Z₀ : ℝ) ≤ 6 * (X₀ : ℝ) / root X₀ η₀ := by
          rw [div_le_div_iff₀ (by exact_mod_cast hZ1) (by unfold root; positivity)]
          have hM3X : (M_top : ℝ) ≤ 3 * (X₀ : ℝ) := by exact_mod_cast hM_le_X3
          nlinarith only [hM3X, hZ_lo, hX₀_pos]
        have hlM_274 : (Real.log (M_top : ℝ)) ^ 274 ≤ (2 : ℝ) ^ 274 * (Real.log (X₀ : ℝ)) ^ 274 :=
          (pow_le_pow_left₀ hlM_pos.le hlM_le 274).trans_eq (mul_pow 2 _ 274)
        have hZ_coll : ((X₀ : ℝ) / root X₀ η₀) * (Real.log (X₀ : ℝ)) ^ 274 ≤ scale X₀ B := by
          unfold scale
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by unfold root; positivity) (Real.rpow_pos_of_pos hlog0_pos B)]
          have hlp : (Real.log (X₀ : ℝ)) ^ 274 * (Real.log (X₀ : ℝ)) ^ B ≤
              (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 290) := by
            rw [← Real.rpow_natCast (Real.log (X₀ : ℝ)) 274, ← Real.rpow_add hlog0_pos]
            exact Real.rpow_le_rpow_of_exponent_le hl0 (by dsimp [D₀]; push_cast; linarith)
          calc (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ 274 * (Real.log (X₀ : ℝ)) ^ B
              = (X₀ : ℝ) * ((Real.log (X₀ : ℝ)) ^ 274 * (Real.log (X₀ : ℝ)) ^ B) := by ring
            _ ≤ (X₀ : ℝ) * (Real.log (X₀ : ℝ)) ^ (B + 7 * D₀ + 290) := mul_le_mul_of_nonneg_left hlp hX₀_pos.le
            _ ≤ (X₀ : ℝ) * root X₀ η₀ := mul_le_mul_of_nonneg_left
                (hmarg_Z.trans (div_le_self (by unfold root; positivity) one_le_two)) hX₀_pos.le
        have hm := mul_le_mul hMZ hlM_274 (pow_nonneg hlM_pos.le 274) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * 3 * (2 : ℝ) ^ 272 by positivity)
        have hstep : 2 * 3 * (2 : ℝ) ^ 272 * ((M_top : ℝ) / (Z₀ : ℝ)) * (Real.log (M_top : ℝ)) ^ 274 ≤
            36 * (2 : ℝ) ^ 546 * (((X₀ : ℝ) / root X₀ η₀) * (Real.log (X₀ : ℝ)) ^ 274) := by
          refine (le_of_eq (by ring)).trans (hm2.trans_eq ?_)
          have h2p : (2 : ℝ) ^ 272 * (2 : ℝ) ^ 274 = (2 : ℝ) ^ 546 := by norm_num
          linear_combination 36 * (((X₀ : ℝ) / root X₀ η₀) * (Real.log (X₀ : ℝ)) ^ 274) * h2p
        exact hstep.trans (mul_le_mul_of_nonneg_left hZ_coll (by positivity))
      -- II.3: Bound `∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α)`
      --       via `odd_sieved_divisor_representation` + `divisor_sum_phase_exchange` + `minor_dyadic_divisor_phase_bound`
      let D_max : ℕ := 2 * Y * (T * T) * (Z₀ ^ 2)
      have hY1 : 1 ≤ Y := le_trans hT1 hT_le_Y
      have hDmax1 : 1 ≤ D_max :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos zero_lt_two hY1) (Nat.mul_pos hT1 hT1)) (pow_pos hZ1 2)
      have hDmax_R : (D_max : ℝ) ≤ 2 * (M_top : ℝ) ^ (5 / 8 : ℝ) := by
        dsimp [D_max]; push_cast
        have hZ2_pow : (Z₀ : ℝ) ^ 2 ≤ (X₀ : ℝ) ^ (2 * η₀) := by
          calc (Z₀ : ℝ) ^ 2 ≤ ((X₀ : ℝ) ^ η₀) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg Z₀) (Nat.floor_le (by unfold root; positivity)) 2
            _ = (X₀ : ℝ) ^ (2 * η₀) := by rw [← Real.rpow_two, ← Real.rpow_mul hX₀_pos.le]; congr 1; ring
        have hTT_r : (T : ℝ) * (T : ℝ) ≤ (X₀ : ℝ) ^ δ := by simpa using hTT_pow
        calc 2 * (Y : ℝ) * ((T : ℝ) * (T : ℝ)) * (Z₀ : ℝ) ^ 2
            ≤ 2 * (X₀ : ℝ) ^ (1 / 2 - δ) * (X₀ : ℝ) ^ δ * (X₀ : ℝ) ^ (2 * η₀) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hYr_le zero_le_two) hTT_r (by positivity) (by positivity))
                hZ2_pow (by positivity) (by positivity)
          _ = 2 * (X₀ : ℝ) ^ (1 / 2 + 2 * η₀) := by
              rw [mul_assoc 2, mul_assoc 2, ← Real.rpow_add hX₀_pos, ← Real.rpow_add hX₀_pos]; congr 2; ring
          _ ≤ 2 * (X₀ : ℝ) ^ (5 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1X₀ (by linarith [hη₀_16])) zero_le_two
          _ ≤ 2 * (M_top : ℝ) ^ (5 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX₀_pos.le (by exact_mod_cast hXM) (by norm_num)) zero_le_two
      have hDmax_23 : (D_max : ℝ) ≤ (M_top : ℝ) ^ (2 / 3 : ℝ) := by
        have h2_24 : (2 : ℝ) ≤ (M_top : ℝ) ^ (1 / 24 : ℝ) := by
          have h12 : (64 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 12 : ℝ) := hX12_64
          have h24_x : (2 : ℝ) ≤ (X₀ : ℝ) ^ (1 / 24 : ℝ) := by
            have hsq : ((X₀ : ℝ) ^ (1 / 24 : ℝ)) ^ 2 = (X₀ : ℝ) ^ (1 / 12 : ℝ) := by
              rw [← Real.rpow_two, ← Real.rpow_mul hX₀_pos.le]; norm_num
            have hnn24 : 0 ≤ (X₀ : ℝ) ^ (1 / 24 : ℝ) := by positivity
            nlinarith only [h12, hsq, hnn24]
          exact h24_x.trans (Real.rpow_le_rpow hX₀_pos.le (by exact_mod_cast hXM) (by norm_num))
        calc (D_max : ℝ) ≤ 2 * (M_top : ℝ) ^ (5 / 8 : ℝ) := hDmax_R
          _ ≤ (M_top : ℝ) ^ (1 / 24 : ℝ) * (M_top : ℝ) ^ (5 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right h2_24 (by positivity)
          _ = (M_top : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
      have hDmax_M : D_max ≤ M_top := by
        have : (D_max : ℝ) ≤ (M_top : ℝ) :=
          hDmax_23.trans ((Real.rpow_le_rpow_of_exponent_le h1M (by norm_num)).trans_eq (Real.rpow_one _))
        exact_mod_cast this
      have h4Dmax_Q : 4 * D_max ≤ Q_dir := by
        have : 4 * (D_max : ℝ) ≤ (Q_dir : ℝ) := by linarith [hDmax_23, h16_M23_Q, hM23_16]
        exact_mod_cast this
      have hDmax_LD : (D_max : ℝ) ≤ (M_top : ℝ) / L_D := hDmax_23.trans hM23_over_LD
      have hD_sqrt_sc := minor_typeI_sqrt_le_scale hx1 hl0 hB hXM hM_le_X3 hDmax_LD hq_gt hq_hi
      let Rad_D : ℝ := (2 : ℝ) ^ 1028 * (H M_top) ^ 1025 *
        (4 * (M_top : ℝ) ^ 2 / q + 8 * (D_max : ℝ) * (M_top : ℝ) + 4 * (q : ℝ) * (M_top : ℝ))
      -- (a) `-low` piece
      let ψ_low (d₀ : ℕ) : ℝ := if 2 ≤ d₀ then -weight d₀ else 0
      have hψ_low_bd : ∀ d₀ ∈ Icc 1 Y, |ψ_low d₀| ≤ Real.log (M_top : ℝ) * tau d₀ := by
        intro d₀ hd₀
        obtain ⟨hd1, hdY⟩ := mem_Icc.mp hd₀
        dsimp [ψ_low]
        split_ifs with hd2
        · rw [abs_neg]
          have h1 : (1 : ℝ) ≤ tau d₀ := by
            unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          exact (BadModulus.weight_bound hd1 (hdY.trans hYM)).trans (le_mul_of_one_le_right hlM_pos.le h1)
        · rw [abs_zero]; exact mul_nonneg hlM_pos.le (tau_nonneg d₀)
      obtain ⟨C_low, hC_low_bd, hC_low_rep⟩ := odd_sieved_divisor_representation
        hT1 hZ1 hY1 (le_rfl : 2 * Y * (T * T) * (Z₀ ^ 2) ≤ D_max)
        ρ₂ hρ_bd ψ_low hlM_pos.le hψ_low_bd
      let f_low (m : ℕ) : ℂ :=
        (((if Odd m then (1 : ℝ) else 0) * sqZ m * boundedSqPresieve T ρ₂ m *
          (-WeightedPan.low m Y) : ℝ) : ℂ) * phase ((m : ℝ) * α)
      have hlow_pref : ∀ u ≤ M_top,
          ‖∑ m ∈ Icc 1 u, f_low m‖ ≤
            18 * (2 : ℝ) ^ 1030 * scale X₀ B := by
        intro u hu
        have hrep_u : (∑ m ∈ Icc 1 u, f_low m) =
            ∑ m ∈ Icc 1 u, (((∑ d ∈ Icc 1 D_max, if d ∣ m then C_low d else 0) : ℝ) : ℂ) *
              phase ((m : ℝ) * α) := by
          refine sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          have hlw_eq : -WeightedPan.low m Y = ∑ d₀ ∈ Icc 1 Y, if d₀ ∣ m then ψ_low d₀ else 0 := by
            unfold WeightedPan.low; dsimp [ψ_low]; rw [← sum_neg_distrib]
            have hI : Icc 1 Y = insert 1 (Icc 2 Y) := by ext d₀; simp only [mem_Icc, mem_insert]; omega
            rw [hI, sum_insert (by simp), if_pos (one_dvd m), if_neg (by decide : ¬ 2 ≤ 1), zero_add]
            refine sum_congr rfl fun d₀ hd₀ => ?_
            rw [if_pos (mem_Icc.mp hd₀).1]
            split_ifs <;> simp
          dsimp [f_low]; rw [hlw_eq, hC_low_rep m hm1]
        rw [hrep_u, divisor_sum_phase_exchange]
        refine (minor_dyadic_divisor_phase_bound hM3 hDmax1 hDmax_M hu hq1 hqQ hQ_QM h4Dmax_Q
          hcop happrox (by positivity) C_low hC_low_bd).trans ?_
        change 2 * Real.log (M_top : ℝ) * (Nat.log 2 D_max + 1 : ℝ) * Real.sqrt Rad_D ≤
          18 * (2 : ℝ) ^ 1030 * scale X₀ B
        have hlog2_D : (Nat.log 2 D_max + 1 : ℝ) ≤ 3 * Real.log (M_top : ℝ) :=
          (by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hDmax_M) 1 :
            (Nat.log 2 D_max + 1 : ℝ) ≤ (Nat.log 2 M_top + 1 : ℝ)).trans hlog2_cnt
        have hlog3 : 2 * Real.log (M_top : ℝ) * (Nat.log 2 D_max + 1 : ℝ) ≤
            6 * (Real.log (M_top : ℝ)) ^ 3 := by
          have hL23 : (Real.log (M_top : ℝ)) ^ 2 ≤ (Real.log (M_top : ℝ)) ^ 3 := pow_le_pow_right₀ hlM1 (by decide)
          nlinarith only [hL23, hlog2_D, hlM_pos]
        calc 2 * Real.log (M_top : ℝ) * (Nat.log 2 D_max + 1 : ℝ) * Real.sqrt Rad_D
            ≤ (6 * (Real.log (M_top : ℝ)) ^ 3) * Real.sqrt Rad_D :=
              mul_le_mul_of_nonneg_right hlog3 (Real.sqrt_nonneg _)
          _ = 6 * ((Real.log (M_top : ℝ)) ^ 3 * Real.sqrt Rad_D) := by ring
          _ ≤ 6 * (3 * (2 : ℝ) ^ 1030 * scale X₀ B) := mul_le_mul_of_nonneg_left hD_sqrt_sc (by norm_num)
          _ = 18 * (2 : ℝ) ^ 1030 * scale X₀ B := by ring
      -- (b) `muTypeI U V m * log m` piece
      let ψ_I (d₀ : ℕ) : ℝ := -gammaUV U V d₀
      have hψ_I_bd : ∀ d₀ ∈ Icc 1 (U * V), |ψ_I d₀| ≤ 1 * tau d₀ := fun d₀ _ => by
        dsimp [ψ_I]; rw [abs_neg, one_mul]; exact gammaUV_abs_le_tau U V d₀
      have hD_UV_le : 2 * (U * V) * (T * T) * (Z₀ ^ 2) ≤ D_max :=
        Nat.mul_le_mul_right (Z₀ ^ 2) (Nat.mul_le_mul_right (T * T) (Nat.mul_le_mul_left 2 hUV_Y))
      obtain ⟨C_I, hC_I_bd, hC_I_rep⟩ := odd_sieved_divisor_representation
        hT1 hZ1 (Nat.mul_pos hU1 hV1) hD_UV_le ρ₂ hρ_bd ψ_I zero_le_one hψ_I_bd
      let f_muI (m : ℕ) : ℂ :=
        (((if Odd m then (1 : ℝ) else 0) * sqZ m * boundedSqPresieve T ρ₂ m *
          muTypeI U V m : ℝ) : ℂ) * phase ((m : ℝ) * α)
      have hmuI_pref : ∀ u ∈ Icc Y M_top,
          ‖∑ m ∈ Ioc Y u, f_muI m‖ ≤
            36 * ((Real.log (M_top : ℝ)) ^ 2 * Real.sqrt Rad_D) := by
        intro u hu
        obtain ⟨hYu, huM⟩ := mem_Icc.mp hu
        have hIcc_diff : ∀ w ≤ M_top,
            ‖∑ m ∈ Icc 1 w, f_muI m‖ ≤
            6 * (Real.log (M_top : ℝ)) ^ 2 * Real.sqrt Rad_D := by
          intro w hw
          have hrep_w : (∑ m ∈ Icc 1 w, f_muI m) =
              ∑ m ∈ Icc 1 w, (((∑ d ∈ Icc 1 D_max, if d ∣ m then C_I d else 0) : ℝ) : ℂ) *
                phase ((m : ℝ) * α) := by
            refine sum_congr rfl fun m hm => ?_
            have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
            have hmuI_eq : muTypeI U V m = ∑ d₀ ∈ Icc 1 (U * V), if d₀ ∣ m then ψ_I d₀ else 0 := by
              unfold muTypeI; dsimp [ψ_I]
              have hset : m.divisors.filter (fun d₀ => d₀ ≤ U * V) =
                  (Icc 1 (U * V)).filter (fun d₀ => d₀ ∣ m) := by
                ext d₀; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
                exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm1, h.2⟩, h.1.1⟩,
                       fun h => ⟨⟨h.2, (show m ≠ 0 by omega)⟩, h.1.2⟩⟩
              rw [hset, sum_filter, ← sum_neg_distrib]
              exact sum_congr rfl fun d₀ _ => by split_ifs <;> simp
            dsimp [f_muI]; rw [hmuI_eq, hC_I_rep m hm1]
          rw [hrep_w, divisor_sum_phase_exchange]
          refine (minor_dyadic_divisor_phase_bound hM3 hDmax1 hDmax_M hw hq1 hqQ hQ_QM h4Dmax_Q
            hcop happrox (by norm_num : (0 : ℝ) ≤ 2 * 1) C_I hC_I_bd).trans ?_
          change 2 * 1 * (Nat.log 2 D_max + 1 : ℝ) * Real.sqrt Rad_D ≤
            6 * (Real.log (M_top : ℝ)) ^ 2 * Real.sqrt Rad_D
          have hlog2_D : (Nat.log 2 D_max + 1 : ℝ) ≤ 3 * (Real.log (M_top : ℝ)) ^ 2 := by
            have h1 : (Nat.log 2 D_max + 1 : ℝ) ≤ 3 * Real.log (M_top : ℝ) :=
              (by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hDmax_M) 1 :
                (Nat.log 2 D_max + 1 : ℝ) ≤ (Nat.log 2 M_top + 1 : ℝ)).trans hlog2_cnt
            have h2 : Real.log (M_top : ℝ) ≤ (Real.log (M_top : ℝ)) ^ 2 := by nlinarith only [hlM1]
            linarith only [h1, h2]
          have : 2 * 1 * (Nat.log 2 D_max + 1 : ℝ) ≤ 6 * (Real.log (M_top : ℝ)) ^ 2 := by linarith
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        have hI : Icc 1 u = Icc 1 Y ∪ Ioc Y u := by
          ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
        have hdisj : Disjoint (Icc 1 Y) (Ioc Y u) := by
          rw [disjoint_left]; intro m h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
        have hsub_u : (∑ m ∈ Ioc Y u, f_muI m) =
            (∑ m ∈ Icc 1 u, f_muI m) - (∑ m ∈ Icc 1 Y, f_muI m) := by
          rw [hI, sum_union hdisj]; ring
        rw [hsub_u]
        have hb1 := hIcc_diff u huM
        have hb2 := hIcc_diff Y hYM
        have hrt_nn : 0 ≤ (Real.log (M_top : ℝ)) ^ 2 * Real.sqrt Rad_D :=
          mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
        exact (norm_sub_le _ _).trans (by linarith only [hb1, hb2, hrt_nn])
      have hmuI_log_bd : ‖∑ m ∈ Ioc Y M_top,
          (((if Odd m then (1 : ℝ) else 0) * sqZ m * boundedSqPresieve T ρ₂ m *
            (muTypeI U V m * Real.log (m : ℝ)) : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
          432 * (2 : ℝ) ^ 1030 * scale X₀ B := by
        have hrw : (∑ m ∈ Ioc Y M_top,
            (((if Odd m then (1 : ℝ) else 0) * sqZ m * boundedSqPresieve T ρ₂ m *
              (muTypeI U V m * Real.log (m : ℝ)) : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
            ∑ m ∈ Ioc Y M_top, ((Real.log (m : ℝ) : ℝ) : ℂ) * f_muI m :=
          sum_congr rfl fun m _ => by dsimp [f_muI]; push_cast; ring
        rw [hrw]
        have hab := abel_direct_log_Ioc_complex hY1 hYM le_rfl f_muI
          (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))) hmuI_pref
        refine hab.trans ?_
        calc 4 * (36 * ((Real.log (M_top : ℝ)) ^ 2 * Real.sqrt Rad_D)) * Real.log (M_top : ℝ)
            = 144 * ((Real.log (M_top : ℝ)) ^ 3 * Real.sqrt Rad_D) := by ring
          _ ≤ 144 * (3 * (2 : ℝ) ^ 1030 * scale X₀ B) := mul_le_mul_of_nonneg_left hD_sqrt_sc (by norm_num)
          _ = 432 * (2 : ℝ) ^ 1030 * scale X₀ B := by ring
      have hlow_ioc_bd : ‖∑ m ∈ Ioc Y M_top,
          (((if Odd m then (1 : ℝ) else 0) * sqZ m * boundedSqPresieve T ρ₂ m *
            (-WeightedPan.low m Y) : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
          36 * (2 : ℝ) ^ 1030 * scale X₀ B := by
        change ‖∑ m ∈ Ioc Y M_top, f_low m‖ ≤ 36 * (2 : ℝ) ^ 1030 * scale X₀ B
        have hI : Icc 1 M_top = Icc 1 Y ∪ Ioc Y M_top := by
          ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
        have hdisj : Disjoint (Icc 1 Y) (Ioc Y M_top) := by
          rw [disjoint_left]; intro m h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
        have hsub : (∑ m ∈ Ioc Y M_top, f_low m) =
            (∑ m ∈ Icc 1 M_top, f_low m) - (∑ m ∈ Icc 1 Y, f_low m) := by
          rw [hI, sum_union hdisj]; ring
        rw [hsub]
        exact (norm_sub_le _ _).trans (by linarith [hlow_pref M_top le_rfl, hlow_pref Y hYM])
      have hsiev_min_bd : ‖∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
          468 * (2 : ℝ) ^ 1030 * scale X₀ B := by
        have hsplit_F : (∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α)) =
            (∑ m ∈ Ioc Y M_top,
              (((if Odd m then (1 : ℝ) else 0) * sqZ m * boundedSqPresieve T ρ₂ m *
                (-WeightedPan.low m Y) : ℝ) : ℂ) * phase ((m : ℝ) * α)) +
            (∑ m ∈ Ioc Y M_top,
              (((if Odd m then (1 : ℝ) else 0) * sqZ m * boundedSqPresieve T ρ₂ m *
                (muTypeI U V m * Real.log (m : ℝ)) : ℝ) : ℂ) * phase ((m : ℝ) * α)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun m _ => by dsimp [F_min]; push_cast; ring
        rw [hsplit_F]
        exact (norm_add_le _ _).trans ((add_le_add hlow_ioc_bd hmuI_log_bd).trans_eq (by ring))
      -- Combine `hvm_min_bd`, `htail_min`, and `hsiev_min_bd`
      have hrest_min_bd : ‖∑ m ∈ Ioc Y M_top,
          ((F_min m * (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
          (36 * (2 : ℝ) ^ 546 + 468 * (2 : ℝ) ^ 1030) * scale X₀ B := by
        have htri := norm_sub_rev
          (∑ m ∈ Ioc Y M_top, ((F_min m * (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α))
          (∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α))
        have h1 : ‖∑ m ∈ Ioc Y M_top, ((F_min m * (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ ≤
            ‖(∑ m ∈ Ioc Y M_top, ((F_min m * (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α)) -
              (∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α))‖ +
            ‖∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α)‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            ((∑ m ∈ Ioc Y M_top, ((F_min m * (if Squarefree m then (1 : ℝ) else 0) : ℝ) : ℂ) * phase ((m : ℝ) * α)) -
              (∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α)))
            (∑ m ∈ Ioc Y M_top, ((F_min m * sqZ m : ℝ) : ℂ) * phase ((m : ℝ) * α))
        linarith only [h1, htail_min, hsiev_min_bd]
      have hmaj_nn : 0 ≤ (2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000) * scale X₀ B :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith only [hB_bv, hM_log, hM_pl])) hsc_nn
      have hc_546 : 36 * (2 : ℝ) ^ 546 ≤ 1000 * (2 : ℝ) ^ 1030 := by norm_num
      have hc_sc := mul_le_mul_of_nonneg_right hc_546 hsc_nn
      have hrest_dist :
          (36 * (2 : ℝ) ^ 546 + 468 * (2 : ℝ) ^ 1030) * scale X₀ B =
          (36 * (2 : ℝ) ^ 546) * scale X₀ B + 468 * (2 : ℝ) ^ 1030 * scale X₀ B := by ring
      have hrhs_min :
          ((2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000) +
            2000 * (2 : ℝ) ^ 1030 + 100) * scale X₀ B =
          (2 : ℝ) ^ (7 * D₀ + 600) * (B_bv + M_log + M_pl + 1000) * scale X₀ B +
          2000 * (2 : ℝ) ^ 1030 * scale X₀ B + 100 * scale X₀ B := by ring
      exact (norm_add_le _ _).trans
        (by linarith only [hvm_min_bd, hrest_min_bd, hrest_dist, hrhs_min, hmaj_nn, hc_sc, hsc_nn, h2_1030_sc])
  exact (norm_add_le _ _).trans ((add_le_add hshort_bd hlong_bd).trans_eq (by dsimp [K_big]; ring))

/-- Explicit composite-filtered (`2 ≤ m ∧ ¬ m.Prime`, i.e., `ω(m) ≥ 2` on squarefree `m`)
    form of `Paper 7`, Theorem 1.5(ii) (`S_{f_R^{odd}}(α)`): since `K_{U, V}(1) = 0` and
    `K_{U, V}(p) = 0` for every prime `p`, restricting to composite squarefree odd `m` leaves
    `S_{f_R^{odd}}(α)` unchanged and satisfies the exact same uniform bound `K * scale X₀ B`. -/
theorem unconditional_odd_presieved_strict_composite_exp_sum_bound
    {δ α_U B : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X₀ : ℕ in atTop,
      ∀ (H : ℕ) (ρ₂ : ℕ → ℝ) (α : ℝ),
        H ≤ X₀ →
        ρ₂ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ₂ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X₀ δ), |ρ₂ u| ≤ 1) →
        let T := presieveCut X₀ δ
        let Y := asymYDeltaSq X₀ δ B
        let U := asymCutU X₀ α_U
        let V := asymCutVSq X₀ δ α_U B
        ‖∑ m ∈ (Icc 1 (X₀ + 2 * H)).filter (fun m => Odd m ∧ Squarefree m ∧ 2 ≤ m ∧ ¬ m.Prime),
          ((boundedSqPresieve T ρ₂ m * K_UVY U V Y m : ℝ) : ℂ) *
            phase ((m : ℝ) * α)‖ ≤
          K * scale X₀ B := by
  obtain ⟨K, hK, hexp⟩ :=
    unconditional_odd_presieved_composite_exp_sum_bound hδ0 hδ1 hα0 hα1 hB
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hV_ge1 : ∀ᶠ X : ℕ in atTop, 1 ≤ asymCutVSq X δ α_U B := by
    let η_R : ℝ := (1 / 2 - 2 * δ - α_U) / 2
    filter_upwards [margin (4 * (B + 450) + 270) ((1 / 2 - δ - α_U) / 2) (by linarith),
      hU_ge2, absorb B] with X hm hU2 hxB
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1X : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hU1 : 1 ≤ asymCutU X α_U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    unfold asymCutVSq asymCutV
    rw [max_eq_right hU1, Nat.le_div_iff_mul_le hU1, one_mul]
    have h2U : 2 * (asymCutU X α_U : ℝ) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (B + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [hxB.2.1]) _)]
      calc 2 * (asymCutU X α_U : ℝ) * (Real.log (X : ℝ)) ^ (4 * (B + 450) + 270)
          ≤ 2 * (X : ℝ) ^ α_U * (root X ((1 / 2 - δ - α_U) / 2) / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) zero_le_two)
              hm (by positivity) (by positivity)
        _ = (X : ℝ) ^ (α_U + (1 / 2 - δ - α_U) / 2) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ α_U * ((X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) / 2) =
                (X : ℝ) ^ α_U * (X : ℝ) ^ ((1 / 2 - δ - α_U) / 2) by ring,
              ← Real.rpow_add hXp]
        _ ≤ (X : ℝ) ^ (1 / 2 - δ) := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (B + 450) + 270))
    have hU1r : (1 : ℝ) ≤ asymCutU X α_U := by exact_mod_cast hU1
    have hYr : (asymCutU X α_U : ℝ) ≤ (asymYDeltaSq X δ B : ℝ) := by
      unfold asymYDeltaSq asymYDelta yDeltaGen; linarith
    exact_mod_cast hYr
  refine ⟨K, hK, ?_⟩
  filter_upwards [hexp, hU_ge2, hV_ge1] with X₀ hexp_X hU2 hV1 H ρ₂ α hH hρ1 hρ_sf hρ_bd
  dsimp only
  have hU1 : 1 ≤ asymCutU X₀ α_U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have heq :
      (∑ m ∈ (Icc 1 (X₀ + 2 * H)).filter (fun m => Odd m ∧ Squarefree m ∧ 2 ≤ m ∧ ¬ m.Prime),
        ((boundedSqPresieve (presieveCut X₀ δ) ρ₂ m *
          K_UVY (asymCutU X₀ α_U) (asymCutVSq X₀ δ α_U B) (asymYDeltaSq X₀ δ B) m : ℝ) : ℂ) *
          phase ((m : ℝ) * α)) =
      ∑ m ∈ (Icc 1 (X₀ + 2 * H)).filter (fun m => Odd m ∧ Squarefree m),
        ((boundedSqPresieve (presieveCut X₀ δ) ρ₂ m *
          K_UVY (asymCutU X₀ α_U) (asymCutVSq X₀ δ α_U B) (asymYDeltaSq X₀ δ B) m : ℝ) : ℂ) *
          phase ((m : ℝ) * α) := by
    apply sum_subset
    · intro m hm
      obtain ⟨hI, ho, hsf, _⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hI, ho, hsf⟩
    · intro m hm hnot
      obtain ⟨hI, ho, hsf⟩ := mem_filter.mp hm
      have hm1 : 1 ≤ m := (mem_Icc.mp hI).1
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · rw [K_UVY_one, mul_zero, Complex.ofReal_zero, zero_mul]
      · have hp : m.Prime := by
          by_contra hnp
          exact hnot (mem_filter.mpr ⟨hI, ho, hsf, hm2, hnp⟩)
        rw [K_UVY_prime hU1 hV1 hp, mul_zero, Complex.ofReal_zero, zero_mul]
  rw [heq]
  exact hexp_X H ρ₂ α hH hρ1 hρ_sf hρ_bd

end

#print axioms divisor_sum_phase_exchange
#print axioms fiber_high_sqfactor_tail_complex
#print axioms minor_vonMangoldt_Icc_bound
#print axioms odd_sieved_divisor_representation
#print axioms presieved_typeI_rest_abs_le
#print axioms major_rational_odd_presieved_ioc_bound
#print axioms minor_typeI_sqrt_le_scale
#print axioms unconditional_odd_presieved_composite_exp_sum_bound
#print axioms unconditional_odd_presieved_strict_composite_exp_sum_bound

end GoldbachZfcReduction.Paper7ShortExpSum
