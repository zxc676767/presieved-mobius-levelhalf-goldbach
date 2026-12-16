import Paper7KernelContinuum

/- Paper 7, Theorem 1.4 (`thm:presieved`), Clauses (v) and (vii) — Complete Premiseless ZFC Closure:
   1. Full-modulus progression prefix envelope `fullProgErr` (uniform across all moduli `1 ≤ d ≤ Q`,
      both odd and even) and divisor-power Cauchy-Schwarz against `Paper7FullSiegelWalfisz.unconditional_full_bv`.
   2. Exact coprime lattice progression counting `copLatticeCount_approx` via Chinese Remainder
      Theorem and untruncated radical Moebius summation (`Paper7KernelContinuum.radical_lcm_mobius_sum`),
      together with discrete direct and reflected logarithmic Abel summation.
   3. Direct multiplicative `plainInv` / `logInv` local cancellation identities
      (`invCop_low_r1`, `invCop_low_gt1_annihilation`, `invCop_gammaUV_factorization`) avoiding any
      `gcd(a', b')` auxiliary summation.
   4. Master per-modulus composite `K_UVY` progression cancellation (`per_modulus_composite_K_UVY_bound`)
      uniform over all upper endpoints `t ∈ [Y, X - 1]`.
   5. Complete unconditional ZFC proofs discharging `BilateralTypeIPremise` and `BilateralLeftPeelPremise`:
      - `bilateral_typeI_premise_unconditional` and `theorem14v_bilateral_typeII_RX_unconditional`
        (`Paper 7`, Theorem 1.4(v), `eq:bilateral-typeI-kill`);
      - `bilateral_left_peel_premise_unconditional` and `theorem14vii_bilateral_pure_composite_RX_unconditional`
        (`Paper 7`, Theorem 1.4(vii), `eq:bilateral-pure-composite`);
      - `prime_fiber_divisibility_jump_unconditional` (`Paper 7`, Theorem 1.4(vii), sharp jump of
        `D_{f_R}(p)` from `O_{A, η}(X / (p (log X)^A))` to `-X / p + O_{A, η}(X / (p (log X)^A))` across `p = Y_δ`). -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace GoldbachZfcReduction.Paper7BilateralUnconditional
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales SquareCoordinates SquareMain LogMoment
open KernelSupport KernelMass KernelTransfer ExceptionalCount OrdinaryRange
open VaughanIdentity VaughanDivisors DivisorTail Paper7Series
open OddProgressions Paper7VaughanMu Paper7PartICop PresievedFormula Paper7Square
open Paper7PresievedKernel Paper7BilateralComposite Paper7FullSiegelWalfisz
open Paper7KernelContinuum BVCharacter
open scoped ArithmeticFunction Classical Topology

/- ### 1. Full-Modulus Progression Envelope and High-Square-Factor Correlation Tail -/

def fullProgErr (X d : ℕ) : ℝ :=
  min (BVCharacter.family X d) (5 * (X : ℝ) * Real.log (X : ℝ) / (d : ℝ))

theorem fullProgErr_nonneg {X : ℕ} (hl : 1 ≤ Real.log (X : ℝ)) (d : ℕ) :
    0 ≤ fullProgErr X d := by
  have _ := hl
  exact le_min (BVCharacter.family_nonneg X d) (by positivity)

theorem trivial_prefixSum_bound {X d t : ℕ} (hl : 1 ≤ Real.log (X : ℝ))
    (hd1 : 1 ≤ d) (hdX : d ≤ X) (htX : t ≤ X) :
    |ProgressionBridge.prefixSum X d t - (t : ℝ) * localFactor X d| ≤
      5 * (X : ℝ) * Real.log (X : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le hd_pos (by exact_mod_cast hdX)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hpref_nn : 0 ≤ ProgressionBridge.prefixSum X d t :=
    sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hpref_le : ProgressionBridge.prefixSum X d t ≤
      2 * (X : ℝ) * Real.log (X : ℝ) / (d : ℝ) := by
    let S := (Icc 1 t).filter (fun n => Nat.ModEq d n X)
    have hcard : (S.card : ℝ) ≤ 2 * (X : ℝ) / (d : ℝ) := by
      have hinj : Set.InjOn (fun n => n / d) S := by
        intro n₁ h₁ n₂ h₂ hq
        dsimp at hq
        have hm₁ : n₁ % d = X % d := (mem_filter.mp h₁).2
        have hm₂ : n₂ % d = X % d := (mem_filter.mp h₂).2
        rw [← Nat.div_add_mod n₁ d, ← Nat.div_add_mod n₂ d, hq, hm₁, hm₂]
      have himg : S.image (fun n => n / d) ⊆ Icc 0 (X / d) := by
        intro q hq
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
        have hnt : n ≤ X := (mem_Icc.mp (mem_filter.mp hn).1).2.trans htX
        exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hnt⟩
      have hc_nat : S.card ≤ X / d + 1 := by
        rw [← card_image_of_injOn hinj]
        exact (card_le_card himg).trans (by simp [Nat.card_Icc])
      have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self X d
      have h1_le : (1 : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
        (one_le_div hd_pos).mpr (by exact_mod_cast hdX)
      calc (S.card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by exact_mod_cast hc_nat
        _ ≤ (X : ℝ) / (d : ℝ) + (X : ℝ) / (d : ℝ) := add_le_add hdiv_le h1_le
        _ = 2 * (X : ℝ) / (d : ℝ) := by ring
    unfold ProgressionBridge.prefixSum
    refine (sum_le_card_nsmul S _ (Real.log (X : ℝ)) fun n hn => ?_).trans ?_
    · obtain ⟨hn1, hnt⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnt.trans htX))
    · rw [nsmul_eq_mul]
      calc (S.card : ℝ) * Real.log (X : ℝ)
          ≤ (2 * (X : ℝ) / (d : ℝ)) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right hcard hlog_pos.le
        _ = 2 * (X : ℝ) * Real.log (X : ℝ) / (d : ℝ) := by ring
  have hmain_nn : 0 ≤ (t : ℝ) * localFactor X d :=
    mul_nonneg (Nat.cast_nonneg t) (ProgressionBridge.local_unit hd1).1
  have hmain_le : (t : ℝ) * localFactor X d ≤
      3 * (X : ℝ) * Real.log (X : ℝ) / (d : ℝ) := by
    unfold localFactor
    split_ifs with hc
    · calc (t : ℝ) * (d.totient : ℝ)⁻¹
          ≤ (X : ℝ) * (3 * Real.log (X : ℝ) * (d : ℝ)⁻¹) :=
            mul_le_mul (by exact_mod_cast htX) (BVArithmetic.reciprocal hl hd1 hdX)
              (by positivity) hX_pos.le
        _ = 3 * (X : ℝ) * Real.log (X : ℝ) / (d : ℝ) := by ring
    · rw [mul_zero]; positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hpref_nn, abs_of_nonneg hmain_nn]
  exact (add_le_add hpref_le hmain_le).trans_eq (by ring)

theorem prefixSum_coprime_approx_fullProgErr {X d t : ℕ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hd1 : 1 ≤ d) (hdX : d ≤ X)
    (hc : Nat.Coprime d X) (htX : t ≤ X) :
    |ProgressionBridge.prefixSum X d t - (t : ℝ) * localFactor X d| ≤ fullProgErr X d :=
  le_min (BVCharacter.estimate hd1 hc htX) (trivial_prefixSum_bound hl hd1 hdX htX)

theorem interval_vonMangoldt_prog_approx {X d Y t : ℕ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hd1 : 1 ≤ d) (hdX : d ≤ X)
    (hc : Nat.Coprime d X) (hYt : Y ≤ t) (htX : t ≤ X) :
    |(∑ m ∈ (Ioc Y t).filter (fun m => Nat.ModEq d m X), vonMangoldt m) -
      ((t - Y : ℕ) : ℝ) * localFactor X d| ≤ 2 * fullProgErr X d := by
  have hdiff : (∑ m ∈ (Ioc Y t).filter (fun m => Nat.ModEq d m X), vonMangoldt m) =
      ProgressionBridge.prefixSum X d t - ProgressionBridge.prefixSum X d Y := by
    unfold ProgressionBridge.prefixSum
    have hunion : Icc 1 t = Icc 1 Y ∪ Ioc Y t := by
      ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 Y) (Ioc Y t) :=
      disjoint_left.mpr fun m h1 h2 => by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
    simp only [sum_filter]
    rw [hunion, sum_union hdisj, add_sub_cancel_left]
  rw [hdiff, Nat.cast_sub hYt]
  have h1 := prefixSum_coprime_approx_fullProgErr hl hd1 hdX hc htX
  have h2 := prefixSum_coprime_approx_fullProgErr hl hd1 hdX hc (hYt.trans htX)
  have hrew : (ProgressionBridge.prefixSum X d t - ProgressionBridge.prefixSum X d Y) -
      ((t : ℝ) - (Y : ℝ)) * localFactor X d =
      (ProgressionBridge.prefixSum X d t - (t : ℝ) * localFactor X d) -
      (ProgressionBridge.prefixSum X d Y - (Y : ℝ) * localFactor X d) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

theorem tau_pow_fullProgErr_cauchy {k Q X : ℕ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hQX : Q ≤ X) :
    (∑ q ∈ Icc 1 Q, (tau q) ^ k * fullProgErr X q) ^ 2 ≤
      5 * (2 : ℝ) ^ (2 ^ (2 * k)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (2 ^ (2 * k) + 1) *
        ∑ q ∈ Icc 1 Q, BVCharacter.family X q := by
  let u (q : ℕ) : ℝ := (tau q) ^ k / Real.sqrt (q : ℝ)
  let v (q : ℕ) : ℝ := Real.sqrt (q : ℝ) * fullProgErr X q
  have hprod : ∀ q ∈ Icc 1 Q, (tau q) ^ k * fullProgErr X q = u q * v q := by
    intro q hq
    have hsq_ne : Real.sqrt (q : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by exact_mod_cast (mem_Icc.mp hq).1)
    dsimp [u, v]; field_simp [hsq_ne]; ring
  have hu2 : (∑ q ∈ Icc 1 Q, (u q) ^ 2) ≤
      (2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log (X : ℝ)) ^ (2 ^ (2 * k)) := by
    have heq : ∀ q ∈ Icc 1 Q, (u q) ^ 2 = (tau q) ^ (2 * k) * (q : ℝ)⁻¹ := by
      intro q _
      dsimp [u]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q), ← pow_mul, mul_comm k 2, div_eq_mul_inv]
    rw [sum_congr rfl heq]
    have hHX : H Q ≤ 2 * Real.log (X : ℝ) :=
      (hmono hQX).trans (by unfold H; linarith)
    calc (∑ q ∈ Icc 1 Q, (tau q) ^ (2 * k) * (q : ℝ)⁻¹)
        ≤ (H Q) ^ (2 ^ (2 * k)) := tau_pow_inv_sum (2 * k) Q
      _ ≤ (2 * Real.log (X : ℝ)) ^ (2 ^ (2 * k)) := pow_le_pow_left₀ (hpos Q) hHX _
      _ = (2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log (X : ℝ)) ^ (2 ^ (2 * k)) := mul_pow _ _ _
  have hv2 : (∑ q ∈ Icc 1 Q, (v q) ^ 2) ≤
      5 * (X : ℝ) * Real.log (X : ℝ) * ∑ q ∈ Icc 1 Q, BVCharacter.family X q := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hmin1 : fullProgErr X q ≤ BVCharacter.family X q := min_le_left _ _
    have hmin2 : (q : ℝ) * fullProgErr X q ≤ 5 * (X : ℝ) * Real.log (X : ℝ) :=
      (le_div_iff₀' hq_pos).mp (min_le_right _ _)
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), sq, ← mul_assoc]
    calc (q : ℝ) * fullProgErr X q * fullProgErr X q
        ≤ (5 * (X : ℝ) * Real.log (X : ℝ)) * fullProgErr X q :=
          mul_le_mul_of_nonneg_right hmin2 (fullProgErr_nonneg hl q)
      _ ≤ (5 * (X : ℝ) * Real.log (X : ℝ)) * BVCharacter.family X q :=
          mul_le_mul_of_nonneg_left hmin1 (by positivity)
  rw [sum_congr rfl hprod]
  refine (RootCauchy.finset_cauchy_schwarz _ u v).trans ?_
  calc (∑ q ∈ Icc 1 Q, (u q) ^ 2) * (∑ q ∈ Icc 1 Q, (v q) ^ 2)
      ≤ ((2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log (X : ℝ)) ^ (2 ^ (2 * k))) *
          (5 * (X : ℝ) * Real.log (X : ℝ) * ∑ q ∈ Icc 1 Q, BVCharacter.family X q) :=
        mul_le_mul hu2 hv2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 5 * (2 : ℝ) ^ (2 ^ (2 * k)) * (X : ℝ) * (Real.log (X : ℝ)) ^ (2 ^ (2 * k) + 1) *
          ∑ q ∈ Icc 1 Q, BVCharacter.family X q := by
        rw [pow_succ]; ring

/-- Universal `O(X (log X)^N_tau)` bound on `∑_{1 ≤ m ≤ X - 1} τ(X - m)^10 τ(m)^10` with
    opaque constants `(C_tau, N_tau)` so downstream tactics never expand `2^20`. -/
theorem tau_pow_10_corr_sum_le :
    ∃ C_tau : ℝ, 0 < C_tau ∧ ∃ N_tau : ℕ, ∀ {X : ℕ}, 1 ≤ Real.log (X : ℝ) →
      (∑ m ∈ Icc 1 (X - 1), (tau (X - m)) ^ 10 * (tau m) ^ 10) ≤
        C_tau * (X : ℝ) * (Real.log (X : ℝ)) ^ N_tau := by
  refine ⟨(2 : ℝ) ^ (2 ^ 20), pow_pos zero_lt_two (2 ^ 20), 2 ^ 20, ?_⟩
  intro X hl
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  have hsum20 := tau_pow_sum 20 X
  generalize (2 ^ 20 : ℕ) = N at hsum20 ⊢
  have h20_bound : (∑ m ∈ Icc 1 X, (tau m) ^ 20) ≤
      (2 : ℝ) ^ N * (X : ℝ) * (Real.log (X : ℝ)) ^ N := by
    calc (∑ m ∈ Icc 1 X, (tau m) ^ 20)
        ≤ (X : ℝ) * (H X) ^ N := hsum20
      _ ≤ (X : ℝ) * (2 * Real.log (X : ℝ)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos X) hHX N) (Nat.cast_nonneg X)
      _ = (2 : ℝ) ^ N * (X : ℝ) * (Real.log (X : ℝ)) ^ N := by
          rw [mul_pow 2 (Real.log (X : ℝ)) N]; ring
  have hL : (∑ m ∈ Icc 1 (X - 1), ((tau (X - m)) ^ 10) ^ 2) ≤
      (2 : ℝ) ^ N * (X : ℝ) * (Real.log (X : ℝ)) ^ N := by
    have hinj : Set.InjOn (fun m => X - m) (Icc 1 (X - 1)) := by
      intro a ha b hb h; dsimp at h
      have := (mem_Icc.mp ha).2; have := (mem_Icc.mp hb).2; omega
    have heq : (∑ m ∈ Icc 1 (X - 1), ((tau (X - m)) ^ 10) ^ 2) =
        ∑ m ∈ Icc 1 (X - 1), (tau (X - m)) ^ 20 :=
      sum_congr rfl fun m _ => by rw [← pow_mul]
    rw [heq, ← sum_image (f := fun k => (tau k) ^ 20) hinj]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (tau_nonneg _) 20)).trans h20_bound
    intro k hk; obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨by omega, Nat.sub_le X m⟩
  have hR : (∑ m ∈ Icc 1 (X - 1), ((tau m) ^ 10) ^ 2) ≤
      (2 : ℝ) ^ N * (X : ℝ) * (Real.log (X : ℝ)) ^ N := by
    have heq : (∑ m ∈ Icc 1 (X - 1), ((tau m) ^ 10) ^ 2) =
        ∑ m ∈ Icc 1 (X - 1), (tau m) ^ 20 :=
      sum_congr rfl fun m _ => by rw [← pow_mul]
    rw [heq]
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le X 1))
      (fun _ _ _ => pow_nonneg (tau_nonneg _) 20)).trans h20_bound
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (X - 1))
    (fun m => (tau (X - m)) ^ 10) (fun m => (tau m) ^ 10)
  have hsq : (∑ m ∈ Icc 1 (X - 1), (tau (X - m)) ^ 10 * (tau m) ^ 10) ^ 2 ≤
      ((2 : ℝ) ^ N * (X : ℝ) * (Real.log (X : ℝ)) ^ N) ^ 2 := by
    rw [sq ((2 : ℝ) ^ N * (X : ℝ) * (Real.log (X : ℝ)) ^ N)]
    exact hcs.trans (mul_le_mul hL hR (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hnn_l : 0 ≤ ∑ m ∈ Icc 1 (X - 1), (tau (X - m)) ^ 10 * (tau m) ^ 10 :=
    sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 10) (pow_nonneg (tau_nonneg _) 10)
  have hnn_r : 0 ≤ (2 : ℝ) ^ N * (X : ℝ) * (Real.log (X : ℝ)) ^ N :=
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two N) (Nat.cast_nonneg X)) (pow_nonneg hlog_pos.le N)
  rw [← Real.sqrt_sq hnn_l, ← Real.sqrt_sq hnn_r]
  exact Real.sqrt_le_sqrt hsq

theorem squarefree_indicator_sum {m X : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    (if Squarefree m then (1 : ℝ) else 0) =
      ∑ a₀ ∈ Icc 1 X, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0 := by
  have hbad := SquareFactors.nonsquare_indicator hm1 hmX
  have hI : Icc 1 X = insert 1 (Icc 2 X) := by
    ext a₀; simp only [mem_Icc, mem_insert]; omega
  rw [hI, sum_insert (by simp), one_pow, if_pos (one_dvd m), moebius_apply_one, Int.cast_one]
  have h1 : (if Squarefree m then (1 : ℝ) else 0) = 1 - (if Squarefree m then (0 : ℝ) else 1) := by
    split_ifs <;> norm_num
  unfold bad at hbad
  rw [h1, hbad]
  ring

theorem high_sqfactor_set_card_le {X Z₀ : ℕ} (hZ1 : 1 ≤ Z₀) :
    ((((Icc 1 X).filter (fun m => ∃ a₀ ∈ Ioc Z₀ X, a₀ ^ 2 ∣ m)).card : ℕ) : ℝ) ≤
      (X : ℝ) / (Z₀ : ℝ) := by
  let S_hi := (Icc 1 X).filter (fun m => ∃ a₀ ∈ Ioc Z₀ X, a₀ ^ 2 ∣ m)
  let F (a₀ : ℕ) := (Icc 1 X).filter (fun m => a₀ ^ 2 ∣ m)
  have hsub : S_hi ⊆ (Ioc Z₀ X).biUnion F := by
    intro m hm
    obtain ⟨hI, a₀, ha₀, hdvd⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨a₀, ha₀, mem_filter.mpr ⟨hI, hdvd⟩⟩
  have hcard_F : ∀ a₀ ∈ Ioc Z₀ X, ((F a₀).card : ℝ) ≤ (X : ℝ) * ((a₀ : ℝ) ^ 2)⁻¹ := by
    intro a₀ ha₀
    have ha₀_gt : Z₀ < a₀ := (mem_Ioc.mp ha₀).1
    have ha₀_pos : 0 < a₀ := by omega
    have ha2_pos : 0 < a₀ ^ 2 := pow_pos ha₀_pos 2
    have hinj : Set.InjOn (fun m => m / (a₀ ^ 2)) (F a₀) := by
      intro m₁ h₁ m₂ h₂ heq
      dsimp at heq
      have hd₁ := Nat.div_mul_cancel (mem_filter.mp h₁).2
      have hd₂ := Nat.div_mul_cancel (mem_filter.mp h₂).2
      rw [← hd₁, ← hd₂, heq]
    have himg : (F a₀).image (fun m => m / (a₀ ^ 2)) ⊆ Icc 1 (X / (a₀ ^ 2)) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
      obtain ⟨hI, hdvd⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmX⟩ := mem_Icc.mp hI
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdvd) ha2_pos, Nat.div_le_div_right hmX⟩
    have hnat : (F a₀).card ≤ X / (a₀ ^ 2) := by
      rw [← card_image_of_injOn hinj]
      exact (card_le_card himg).trans (by simp [Nat.card_Icc])
    have hreal : ((X / (a₀ ^ 2) : ℕ) : ℝ) ≤ (X : ℝ) * ((a₀ : ℝ) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (a₀ : ℝ) ^ 2)]
      exact_mod_cast Nat.div_mul_le_self X (a₀ ^ 2)
    exact (show ((F a₀).card : ℝ) ≤ _ by exact_mod_cast hnat).trans hreal
  have hbi : (S_hi.card : ℝ) ≤ ∑ a₀ ∈ Ioc Z₀ X, ((F a₀).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  calc (S_hi.card : ℝ) ≤ ∑ a₀ ∈ Ioc Z₀ X, ((F a₀).card : ℝ) := hbi
    _ ≤ ∑ a₀ ∈ Ioc Z₀ X, (X : ℝ) * ((a₀ : ℝ) ^ 2)⁻¹ := sum_le_sum hcard_F
    _ = (X : ℝ) * ∑ a₀ ∈ Ioc Z₀ X, ((a₀ : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ (X : ℝ) * (Z₀ : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_sq_tail_le hZ1) (Nat.cast_nonneg X)
    _ = (X : ℝ) / (Z₀ : ℝ) := (div_eq_mul_inv _ _).symm

/-- High-`a₀ > Z₀` squarefree-sieve remainder bound for any correlation over `s ⊆ Icc 1 (X - 1)`. -/
theorem high_sqfactor_corr_tail {X Z₀ : ℕ} {C_Ψ C_tau : ℝ} {N_tau : ℕ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hZ1 : 1 ≤ Z₀) (hZX : Z₀ ≤ X)
    (hC_Ψ : 0 ≤ C_Ψ) (hC_tau : 0 < C_tau)
    (htau10 : (∑ m ∈ Icc 1 (X - 1), (tau (X - m)) ^ 10 * (tau m) ^ 10) ≤
      C_tau * (X : ℝ) * (Real.log (X : ℝ)) ^ N_tau)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 (X - 1))
    (Ψ : ℕ → ℝ)
    (hΨ : ∀ m ∈ s, |Ψ m| ≤ C_Ψ * (Real.log (X : ℝ)) ^ 3 * (tau (X - m)) ^ 5 * (tau m) ^ 4) :
    |∑ m ∈ s, Ψ m *
      ((if Squarefree m then (1 : ℝ) else 0) -
        ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)| ≤
      C_Ψ * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) *
        (Real.log (X : ℝ)) ^ (N_tau + 3) := by
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hZ_pos : (0 : ℝ) < Z₀ := by exact_mod_cast hZ1
  let S_hi := (Icc 1 X).filter (fun m => ∃ a₀ ∈ Ioc Z₀ X, a₀ ^ 2 ∣ m)
  have hdiff_eq : ∀ m ∈ s,
      (if Squarefree m then (1 : ℝ) else 0) -
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) =
      ∑ a₀ ∈ Ioc Z₀ X, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0 := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp (hs hm)
    rw [squarefree_indicator_sum hm1 (hm2.trans (Nat.sub_le X 1))]
    have hun : Icc 1 X = Icc 1 Z₀ ∪ Ioc Z₀ X := by
      ext a₀; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdj : Disjoint (Icc 1 Z₀) (Ioc Z₀ X) :=
      disjoint_left.mpr fun a₀ h1 h2 => by
        have := (mem_Icc.mp h1).2; have := (mem_Ioc.mp h2).1; omega
    rw [hun, sum_union hdj, add_sub_cancel_left]
  have hsupp : (∑ m ∈ s, Ψ m *
      ((if Squarefree m then (1 : ℝ) else 0) -
        ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)) =
      ∑ m ∈ s.filter (fun m => m ∈ S_hi), Ψ m *
        (∑ a₀ ∈ Ioc Z₀ X, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) := by
    rw [sum_congr rfl fun m hm => congrArg (Ψ m * ·) (hdiff_eq m hm)]
    symm; apply sum_subset (filter_subset _ _)
    intro m hm hnot
    rw [mem_filter] at hnot
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp (hs hm)
    have hno : ¬ ∃ a₀ ∈ Ioc Z₀ X, a₀ ^ 2 ∣ m := fun hex =>
      hnot ⟨hm, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm2.trans (Nat.sub_le X 1)⟩, hex⟩⟩
    push_neg at hno
    rw [sum_eq_zero fun a₀ ha₀ => if_neg (hno a₀ ha₀), mul_zero]
  rw [hsupp]
  let s_hi := s.filter (fun m => m ∈ S_hi)
  have hpt : ∀ m ∈ s_hi,
      |Ψ m * (∑ a₀ ∈ Ioc Z₀ X, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0)| ≤
        C_Ψ * (Real.log (X : ℝ)) ^ 3 * ((tau (X - m)) ^ 5 * (tau m) ^ 5) := by
    intro m hm
    have hms : m ∈ s := (mem_filter.mp hm).1
    obtain ⟨hm1, _⟩ := mem_Icc.mp (hs hms)
    have htail_tau : |∑ a₀ ∈ Ioc Z₀ X, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0| ≤ tau m := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have heq : (∑ a₀ ∈ Ioc Z₀ X, |if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0|) ≤
          ∑ _a₀ ∈ (Ioc Z₀ X).filter (fun a₀ => a₀ ^ 2 ∣ m), (1 : ℝ) := by
        rw [sum_filter]
        refine sum_le_sum fun a₀ _ => ?_
        split_ifs
        · exact_mod_cast abs_moebius_le_one
        · simp
      refine heq.trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one, tau]
      refine Nat.cast_le.mpr (card_le_card fun a₀ ha₀ => ?_)
      have hd2 := (mem_filter.mp ha₀).2
      exact Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self a₀ (by decide)) hd2, by omega⟩
    rw [abs_mul]
    calc |Ψ m| * |∑ a₀ ∈ Ioc Z₀ X, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0|
        ≤ (C_Ψ * (Real.log (X : ℝ)) ^ 3 * (tau (X - m)) ^ 5 * (tau m) ^ 4) * tau m :=
          mul_le_mul (hΨ m hms) htail_tau (abs_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hC_Ψ (pow_nonneg hlog_pos.le 3))
              (pow_nonneg (tau_nonneg _) 5)) (pow_nonneg (tau_nonneg _) 4))
      _ = C_Ψ * (Real.log (X : ℝ)) ^ 3 * ((tau (X - m)) ^ 5 * (tau m) ^ 5) := by ring
  have hcard_shi : (s_hi.card : ℝ) ≤ (X : ℝ) / (Z₀ : ℝ) := by
    have hsub_s : s_hi ⊆ S_hi := fun m hm => (mem_filter.mp hm).2
    exact (show (s_hi.card : ℝ) ≤ (S_hi.card : ℝ) by exact_mod_cast card_le_card hsub_s).trans
      (high_sqfactor_set_card_le hZ1)
  have hcs := GoldbachZfcReduction.finset_sq_sum_le_card_mul_sum_sq s_hi
    (fun m => (tau (X - m)) ^ 5 * (tau m) ^ 5)
  have hsum_sq : (∑ m ∈ s_hi, ((tau (X - m)) ^ 5 * (tau m) ^ 5) ^ 2) ≤
      C_tau * (X : ℝ) * (Real.log (X : ℝ)) ^ N_tau := by
    have heq : (∑ m ∈ s_hi, ((tau (X - m)) ^ 5 * (tau m) ^ 5) ^ 2) =
        ∑ m ∈ s_hi, (tau (X - m)) ^ 10 * (tau m) ^ 10 :=
      sum_congr rfl fun m _ => by ring
    rw [heq]
    exact (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hs)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 10) (pow_nonneg (tau_nonneg _) 10))).trans htau10
  have hprod_sq : (∑ m ∈ s_hi, (tau (X - m)) ^ 5 * (tau m) ^ 5) ^ 2 ≤
      (Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau) ^ 2 := by
    have h1 : (∑ m ∈ s_hi, (tau (X - m)) ^ 5 * (tau m) ^ 5) ^ 2 ≤
        ((X : ℝ) / (Z₀ : ℝ)) * (C_tau * (X : ℝ) * (Real.log (X : ℝ)) ^ N_tau) :=
      hcs.trans (mul_le_mul hcard_shi hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    refine h1.trans ?_
    have h1L : (Real.log (X : ℝ)) ^ N_tau ≤ ((Real.log (X : ℝ)) ^ N_tau) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ N_tau := one_le_pow₀ hl
      nlinarith
    generalize (Real.log (X : ℝ)) ^ N_tau = LN at h1L ⊢
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hC_tau.le, Real.sq_sqrt hZ_pos.le]
    calc ((X : ℝ) / (Z₀ : ℝ)) * (C_tau * (X : ℝ) * LN)
        = (C_tau * ((X : ℝ) ^ 2 / (Z₀ : ℝ))) * LN := by ring
      _ ≤ (C_tau * ((X : ℝ) ^ 2 / (Z₀ : ℝ))) * LN ^ 2 :=
          mul_le_mul_of_nonneg_left h1L (by positivity)
  have hnn1 : 0 ≤ ∑ m ∈ s_hi, (tau (X - m)) ^ 5 * (tau m) ^ 5 :=
    sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 5) (pow_nonneg (tau_nonneg _) 5)
  have hnn2 : 0 ≤ Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (pow_nonneg hlog_pos.le N_tau)
  have hrt : (∑ m ∈ s_hi, (tau (X - m)) ^ 5 * (tau m) ^ 5) ≤
      Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ N_tau := by
    rw [← Real.sqrt_sq hnn1, ← Real.sqrt_sq hnn2]
    exact Real.sqrt_le_sqrt hprod_sq
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
  rw [← mul_sum, pow_add (Real.log (X : ℝ)) N_tau 3]
  generalize (Real.log (X : ℝ)) ^ N_tau = LN at hrt ⊢
  calc C_Ψ * (Real.log (X : ℝ)) ^ 3 * (∑ m ∈ s_hi, (tau (X - m)) ^ 5 * (tau m) ^ 5)
      ≤ C_Ψ * (Real.log (X : ℝ)) ^ 3 *
          (Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) * LN) :=
        mul_le_mul_of_nonneg_left hrt (by positivity)
    _ = C_Ψ * Real.sqrt C_tau * ((X : ℝ) / Real.sqrt (Z₀ : ℝ)) *
          (LN * (Real.log (X : ℝ)) ^ 3) := by ring

/- ### 2. Exact Coprime Lattice Progression Counting and Discrete Abel Summation -/

def copLatticeCount (X d L Y s : ℕ) : ℕ :=
  ((Ioc Y s).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X ∧ L ∣ m)).card

theorem range_mod_card {P r₀ : ℕ} (hP : 0 < P) (hr₀ : r₀ < P) (N : ℕ) :
    ((range N).filter (fun m => m % P = r₀)).card =
      N / P + if r₀ < N % P then 1 else 0 := by
  let Q := N / P + if r₀ < N % P then 1 else 0
  have hbij : (range Q).image (fun q => q * P + r₀) =
      (range N).filter (fun m => m % P = r₀) := by
    ext m
    simp only [mem_image, mem_range, mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hmod : (q * P + r₀) % P = r₀ := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr₀]
      have hlt : q * P + r₀ < N := by
        have hN_eq := (Nat.div_add_mod N P).symm
        rw [mul_comm P (N / P)] at hN_eq
        dsimp [Q] at hq
        split_ifs at hq with hrem
        · by_cases hq_eq : q = N / P
          · subst hq_eq; omega
          · have hq_lt : q + 1 ≤ N / P := by omega
            have hmul : q * P + P ≤ (N / P) * P := by
              simpa [add_mul, one_mul] using Nat.mul_le_mul_right P hq_lt
            omega
        · have hq_lt : q + 1 ≤ N / P := by omega
          have hmul : q * P + P ≤ (N / P) * P := by
            simpa [add_mul, one_mul] using Nat.mul_le_mul_right P hq_lt
          omega
      exact ⟨hlt, hmod⟩
    · rintro ⟨hmN, hmod⟩
      refine ⟨m / P, ?_, ?_⟩
      · dsimp [Q]
        have hm_eq : (m / P) * P + r₀ = m := by
          have := Nat.div_add_mod m P
          rw [mul_comm P (m / P), hmod] at this; exact this
        have hN_eq : (N / P) * P + N % P = N := by
          have := Nat.div_add_mod N P; rwa [mul_comm P (N / P)] at this
        by_cases hlt_div : m / P < N / P
        · split_ifs <;> omega
        · have hge_div : N / P ≤ m / P := not_lt.mp hlt_div
          have hle_div : m / P ≤ N / P := Nat.div_le_div_right hmN.le
          have heq_div : m / P = N / P := by omega
          have hrem : r₀ < N % P := by
            rw [heq_div] at hm_eq; omega
          rw [if_pos hrem, heq_div]; omega
      · have := Nat.div_add_mod m P
        rw [mul_comm P (m / P), hmod] at this; exact this
  rw [← hbij, card_image_of_injOn]
  · exact card_range Q
  · intro q₁ _ q₂ _ heq
    dsimp at heq
    exact Nat.eq_of_mul_eq_mul_right hP (Nat.add_right_cancel heq)

theorem ioc_mod_card_approx {P r₀ Y s : ℕ} (hP : 0 < P) (hr₀ : r₀ < P) (hYs : Y ≤ s) :
    |(((Ioc Y s).filter (fun m => m % P = r₀)).card : ℝ) -
      ((s - Y : ℕ) : ℝ) / (P : ℝ)| ≤ 1 := by
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hsub : range (Y + 1) ⊆ range (s + 1) := range_mono (by omega)
  have hsdiff : Ioc Y s = range (s + 1) \ range (Y + 1) := by
    ext m; simp only [mem_Ioc, mem_sdiff, mem_range]; omega
  have hfilt_sdiff : (Ioc Y s).filter (fun m => m % P = r₀) =
      ((range (s + 1)).filter (fun m => m % P = r₀)) \
      ((range (Y + 1)).filter (fun m => m % P = r₀)) := by
    rw [hsdiff]; ext m; simp only [mem_filter, mem_sdiff]; tauto
  have hsub_f : (range (Y + 1)).filter (fun m => m % P = r₀) ⊆
      (range (s + 1)).filter (fun m => m % P = r₀) :=
    filter_subset_filter _ hsub
  have hcard_sub : (((Ioc Y s).filter (fun m => m % P = r₀)).card : ℝ) =
      (((range (s + 1)).filter (fun m => m % P = r₀)).card : ℝ) -
      (((range (Y + 1)).filter (fun m => m % P = r₀)).card : ℝ) := by
    rw [hfilt_sdiff, card_sdiff hsub_f,
      Nat.cast_sub (card_le_card hsub_f)]
  rw [hcard_sub, range_mod_card hP hr₀ (s + 1), range_mod_card hP hr₀ (Y + 1)]
  let N₁ := s + 1
  let N₀ := Y + 1
  have hN1 : (N₁ : ℝ) / (P : ℝ) = ((N₁ / P : ℕ) : ℝ) + ((N₁ % P : ℕ) : ℝ) / (P : ℝ) := by
    have hdm := Nat.div_add_mod N₁ P
    have hcast : (P : ℝ) * ((N₁ / P : ℕ) : ℝ) + ((N₁ % P : ℕ) : ℝ) = (N₁ : ℝ) := by
      exact_mod_cast hdm
    field_simp [hP_pos.ne']; linarith
  have hN0 : (N₀ : ℝ) / (P : ℝ) = ((N₀ / P : ℕ) : ℝ) + ((N₀ % P : ℕ) : ℝ) / (P : ℝ) := by
    have hdm := Nat.div_add_mod N₀ P
    have hcast : (P : ℝ) * ((N₀ / P : ℕ) : ℝ) + ((N₀ % P : ℕ) : ℝ) = (N₀ : ℝ) := by
      exact_mod_cast hdm
    field_simp [hP_pos.ne']; linarith
  have hsY : ((s - Y : ℕ) : ℝ) / (P : ℝ) = (N₁ : ℝ) / (P : ℝ) - (N₀ : ℝ) / (P : ℝ) := by
    rw [Nat.cast_sub hYs]; dsimp [N₁, N₀]; push_cast; ring
  let b₁ : ℝ := if r₀ < N₁ % P then 1 else 0
  let b₀ : ℝ := if r₀ < N₀ % P then 1 else 0
  have hc1 : (((N₁ / P + if r₀ < N₁ % P then 1 else 0 : ℕ) : ℝ)) = ((N₁ / P : ℕ) : ℝ) + b₁ := by
    dsimp [b₁]; split_ifs <;> push_cast <;> ring
  have hc0 : (((N₀ / P + if r₀ < N₀ % P then 1 else 0 : ℕ) : ℝ)) = ((N₀ / P : ℕ) : ℝ) + b₀ := by
    dsimp [b₀]; split_ifs <;> push_cast <;> ring
  rw [hc1, hc0, hsY, hN1, hN0]
  have hrew : (((N₁ / P : ℕ) : ℝ) + b₁ - (((N₀ / P : ℕ) : ℝ) + b₀)) -
      ((((N₁ / P : ℕ) : ℝ) + ((N₁ % P : ℕ) : ℝ) / (P : ℝ)) -
        (((N₀ / P : ℕ) : ℝ) + ((N₀ % P : ℕ) : ℝ) / (P : ℝ))) =
      (b₁ - b₀) - (((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ)) / (P : ℝ) := by ring
  rw [hrew]
  have hu1_lt : ((N₁ % P : ℕ) : ℝ) < (P : ℝ) := by exact_mod_cast Nat.mod_lt N₁ hP
  have hu0_lt : ((N₀ % P : ℕ) : ℝ) < (P : ℝ) := by exact_mod_cast Nat.mod_lt N₀ hP
  have hu1_nn : (0 : ℝ) ≤ ((N₁ % P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hu0_nn : (0 : ℝ) ≤ ((N₀ % P : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le, div_eq_mul_inv]
  dsimp [b₁, b₀]
  by_cases h1 : r₀ < N₁ % P <;> by_cases h0 : r₀ < N₀ % P
  · rw [if_pos h1, if_pos h0]
    have hlo : -(P : ℝ) ≤ ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) := by linarith
    have hhi : ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) ≤ (P : ℝ) := by linarith
    have hd1 := mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hP_pos.le)
    have hd2 := mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hP_pos.le)
    rw [neg_mul, mul_inv_cancel₀ hP_pos.ne'] at hd1
    rw [mul_inv_cancel₀ hP_pos.ne'] at hd2
    constructor <;> linarith
  · rw [if_pos h1, if_neg h0]
    have hge0 : (0 : ℝ) ≤ ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) := by
      have : N₀ % P ≤ N₁ % P := by omega
      exact sub_nonneg.mpr (by exact_mod_cast this)
    have hhi : ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) ≤ (P : ℝ) := by linarith
    have hd1 : 0 ≤ (((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ)) * (P : ℝ)⁻¹ :=
      mul_nonneg hge0 (inv_nonneg.mpr hP_pos.le)
    have hd2 := mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hP_pos.le)
    rw [mul_inv_cancel₀ hP_pos.ne'] at hd2
    constructor <;> linarith
  · rw [if_neg h1, if_pos h0]
    have hle0 : ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) ≤ 0 := by
      have : N₁ % P ≤ N₀ % P := by omega
      exact sub_nonpos.mpr (by exact_mod_cast this)
    have hlo : -(P : ℝ) ≤ ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) := by linarith
    have hd1 := mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hP_pos.le)
    have hd2 := mul_le_mul_of_nonneg_right hle0 (inv_nonneg.mpr hP_pos.le)
    rw [neg_mul, mul_inv_cancel₀ hP_pos.ne'] at hd1
    rw [zero_mul] at hd2
    constructor <;> linarith
  · rw [if_neg h1, if_neg h0]
    have hlo : -(P : ℝ) ≤ ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) := by linarith
    have hhi : ((N₁ % P : ℕ) : ℝ) - ((N₀ % P : ℕ) : ℝ) ≤ (P : ℝ) := by linarith
    have hd1 := mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hP_pos.le)
    have hd2 := mul_le_mul_of_nonneg_right hhi (inv_nonneg.mpr hP_pos.le)
    rw [neg_mul, mul_inv_cancel₀ hP_pos.ne'] at hd1
    rw [mul_inv_cancel₀ hP_pos.ne'] at hd2
    constructor <;> linarith

theorem crt_ioc_card_approx {d M a Y s : ℕ}
    (hd1 : 1 ≤ d) (hM1 : 1 ≤ M) (hcop : Nat.Coprime d M) (hYs : Y ≤ s) :
    |(((Ioc Y s).filter (fun m => Nat.ModEq d m a ∧ M ∣ m)).card : ℝ) -
      ((s - Y : ℕ) : ℝ) / ((d * M : ℕ) : ℝ)| ≤ 1 := by
  let P := d * M
  have hP : 0 < P := Nat.mul_pos hd1 hM1
  let crt := Nat.chineseRemainder hcop a 0
  let r₀ := crt.val % P
  have hr₀_lt : r₀ < P := Nat.mod_lt _ hP
  have hr₀_mod_P : Nat.ModEq P r₀ crt.val := Nat.mod_modEq crt.val P
  have hr₀_d : Nat.ModEq d r₀ a :=
    (hr₀_mod_P.of_dvd (dvd_mul_right d M)).trans crt.property.1
  have hr₀_M : Nat.ModEq M r₀ 0 :=
    (hr₀_mod_P.of_dvd (dvd_mul_left M d)).trans crt.property.2
  have hfilt : (Ioc Y s).filter (fun m => Nat.ModEq d m a ∧ M ∣ m) =
      (Ioc Y s).filter (fun m => m % P = r₀) := by
    ext m
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hmd, hmM⟩
      have hm_d : Nat.ModEq d m r₀ := hmd.trans hr₀_d.symm
      have hm_M : Nat.ModEq M m r₀ :=
        (Nat.modEq_zero_iff_dvd.mpr hmM).trans hr₀_M.symm
      have hm_P : Nat.ModEq P m r₀ := by
        rcases le_total r₀ m with hle | hle
        · apply Nat.ModEq.symm
          rw [Nat.modEq_iff_dvd' hle]
          exact hcop.mul_dvd_of_dvd_of_dvd
            ((Nat.modEq_iff_dvd' hle).mp hm_d.symm)
            ((Nat.modEq_iff_dvd' hle).mp hm_M.symm)
        · rw [Nat.modEq_iff_dvd' hle]
          exact hcop.mul_dvd_of_dvd_of_dvd
            ((Nat.modEq_iff_dvd' hle).mp hm_d)
            ((Nat.modEq_iff_dvd' hle).mp hm_M)
      change m % P = r₀
      have : m % P = r₀ % P := hm_P
      rwa [Nat.mod_eq_of_lt hr₀_lt] at this
    · intro hmod
      have hm_P : Nat.ModEq P m r₀ := by
        change m % P = r₀ % P; rw [hmod, Nat.mod_eq_of_lt hr₀_lt]
      exact ⟨(hm_P.of_dvd (dvd_mul_right d M)).trans hr₀_d,
        Nat.modEq_zero_iff_dvd.mp ((hm_P.of_dvd (dvd_mul_left M d)).trans hr₀_M)⟩
  rw [hfilt]
  exact ioc_mod_card_approx hP hr₀_lt hYs

theorem coprime_indicator_sqfree_divisors {X : ℕ} (hx1 : 1 ≤ X) (m : ℕ) :
    (if Nat.Coprime m X then (1 : ℝ) else 0) =
      ∑ q₀ ∈ X.divisors.filter Squarefree, if q₀ ∣ m then (moebius q₀ : ℝ) else 0 := by
  let g := Nat.gcd m X
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hx1
  have hset : (X.divisors.filter Squarefree).filter (fun q₀ => q₀ ∣ m) =
      g.divisors.filter Squarefree := by
    ext q₀
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hqX, _⟩, hsf⟩, hqm⟩
      exact ⟨⟨Nat.dvd_gcd hqm hqX, hg_pos.ne'⟩, hsf⟩
    · rintro ⟨⟨hqg, _⟩, hsf⟩
      exact ⟨⟨⟨hqg.trans (Nat.gcd_dvd_right m X), by omega⟩, hsf⟩,
        hqg.trans (Nat.gcd_dvd_left m X)⟩
  rw [← sum_filter, hset]
  have hall : (∑ q₀ ∈ g.divisors.filter Squarefree, (moebius q₀ : ℝ)) =
      ∑ q₀ ∈ g.divisors, (moebius q₀ : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun q₀ _ => ?_
    by_cases hsf : Squarefree q₀
    · rw [if_pos hsf]
    · rw [if_neg hsf, moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero]
  rw [hall, ← Int.cast_sum, GoldbachZfcReduction.sum_moebius_divisors g]
  by_cases hc : Nat.Coprime m X
  · rw [if_pos hc, if_pos hc.gcd_eq_one]; norm_num
  · have hne : g ≠ 1 := fun h1 => hc (Nat.coprime_iff_gcd_eq_one.mpr h1)
    rw [if_neg hc, if_neg hne]; norm_num

/-- Exact untruncated coprime lattice progression count in `(Y, s]` (`1 ≤ d, L`, `Coprime d X`):
    vanishes identically when `¬ Coprime L (d * X)` and equals
    `((s - Y) / d) * (φ(X) / X) / L` up to `≤ (exceptional X).card` when `Coprime L (d * X)`. -/
theorem copLatticeCount_approx {X d L Y s : ℕ}
    (hx1 : 1 ≤ X) (hd1 : 1 ≤ d) (hL1 : 1 ≤ L) (hcd : Nat.Coprime d X) (hYs : Y ≤ s) :
    |(copLatticeCount X d L Y s : ℝ) -
      (if Nat.Coprime L (d * X) then
        (((s - Y : ℕ) : ℝ) / (d : ℝ)) * ((X.totient : ℝ) / (X : ℝ)) / (L : ℝ)
       else 0)| ≤ ((exceptional X).card : ℝ) := by
  by_cases hcL : Nat.Coprime L (d * X)
  · rw [if_pos hcL]
    obtain ⟨hcLd, hcLX⟩ := Nat.coprime_mul_iff_right.mp hcL
    let Sq := X.divisors.filter Squarefree
    have hexpand : (copLatticeCount X d L Y s : ℝ) =
        ∑ q₀ ∈ Sq, (moebius q₀ : ℝ) *
          (((Ioc Y s).filter (fun m => Nat.ModEq d m X ∧ Nat.lcm q₀ L ∣ m)).card : ℝ) := by
      have hcard_sum : ∀ (p : ℕ → Prop) [DecidablePred p],
          (((Ioc Y s).filter p).card : ℝ) = ∑ m ∈ Ioc Y s, if p m then (1 : ℝ) else 0 := by
        intro p _; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      unfold copLatticeCount
      rw [hcard_sum]
      have hpt : ∀ m ∈ Ioc Y s,
          (if Nat.ModEq d m X ∧ Nat.Coprime m X ∧ L ∣ m then (1 : ℝ) else 0) =
            ∑ q₀ ∈ Sq, if Nat.ModEq d m X ∧ Nat.lcm q₀ L ∣ m then (moebius q₀ : ℝ) else 0 := by
        intro m _
        by_cases hmd : Nat.ModEq d m X
        · by_cases hLm : L ∣ m
          · have hlhs : (if Nat.ModEq d m X ∧ Nat.Coprime m X ∧ L ∣ m then (1 : ℝ) else 0) =
                if Nat.Coprime m X then 1 else 0 := by
              by_cases hc : Nat.Coprime m X <;> simp [hmd, hLm, hc]
            rw [hlhs, coprime_indicator_sqfree_divisors hx1 m]
            refine sum_congr rfl fun q₀ _ => ?_
            simp only [Nat.lcm_dvd_iff, hmd, hLm, and_true, true_and]
          · have hno1 : ¬ (Nat.ModEq d m X ∧ Nat.Coprime m X ∧ L ∣ m) := fun h => hLm h.2.2
            rw [if_neg hno1]; symm
            exact sum_eq_zero fun q₀ _ => if_neg (fun h => hLm (Nat.lcm_dvd_iff.mp h.2).2)
        · have hno2 : ¬ (Nat.ModEq d m X ∧ Nat.Coprime m X ∧ L ∣ m) := fun h => hmd h.1
          rw [if_neg hno2]; symm
          exact sum_eq_zero fun q₀ _ => if_neg (fun h => hmd h.1)
      rw [sum_congr rfl hpt, sum_comm]
      refine sum_congr rfl fun q₀ _ => ?_
      rw [hcard_sum, mul_sum]
      exact sum_congr rfl fun m _ => by split_ifs <;> ring
    have hmain_eq : (((s - Y : ℕ) : ℝ) / (d : ℝ)) * ((X.totient : ℝ) / (X : ℝ)) / (L : ℝ) =
        ∑ q₀ ∈ Sq, (moebius q₀ : ℝ) * (((s - Y : ℕ) : ℝ) / ((d * Nat.lcm q₀ L : ℕ) : ℝ)) := by
      have hrad := Paper7KernelContinuum.radical_lcm_mobius_sum hx1 hL1
      rw [if_pos hcLX.symm] at hrad
      calc (((s - Y : ℕ) : ℝ) / (d : ℝ)) * ((X.totient : ℝ) / (X : ℝ)) / (L : ℝ)
          = (((s - Y : ℕ) : ℝ) / (d : ℝ)) * (((X.totient : ℝ) / (X : ℝ)) / (L : ℝ)) := by ring
        _ = (((s - Y : ℕ) : ℝ) / (d : ℝ)) *
              ∑ q₀ ∈ Sq, (moebius q₀ : ℝ) / (Nat.lcm q₀ L : ℝ) := by rw [← hrad]
        _ = ∑ q₀ ∈ Sq, (moebius q₀ : ℝ) *
              (((s - Y : ℕ) : ℝ) / ((d * Nat.lcm q₀ L : ℕ) : ℝ)) := by
            rw [mul_sum]
            refine sum_congr rfl fun q₀ _ => ?_
            rw [Nat.cast_mul]; ring
    rw [hexpand, hmain_eq, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul Sq _ (1 : ℝ) fun q₀ hq => ?_).trans ?_
    · have hqX : q₀ ∣ X := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
      have hq1 : 1 ≤ q₀ := Nat.pos_of_dvd_of_pos hqX hx1
      have hlcm1 : 1 ≤ Nat.lcm q₀ L := Nat.lcm_pos hq1 hL1
      have hdq : Nat.Coprime d q₀ := hcd.coprime_dvd_right hqX
      have hcop_dl : Nat.Coprime d (Nat.lcm q₀ L) :=
        (Nat.Coprime.mul_right hdq hcLd.symm).coprime_dvd_right (Nat.lcm_dvd_mul q₀ L)
      have hmu : |(moebius q₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      rw [← mul_sub, abs_mul]
      exact mul_le_one₀ hmu (abs_nonneg _) (crt_ioc_card_approx hd1 hlcm1 hcop_dl hYs)
    · rw [nsmul_eq_mul, mul_one]
      exact_mod_cast Paper7KernelContinuum.sqfree_divisors_card_le_exceptional hx1
  · rw [if_neg hcL, sub_zero]
    have hemp : (Ioc Y s).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X ∧ L ∣ m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro m _ ⟨hmod, hcm, hLm⟩
      have hLX : Nat.Coprime L X := hcm.coprime_dvd_left hLm
      have hmd : Nat.Coprime m d := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
        have hm_eq : m % d = X % d := hmod
        rw [hm_eq, ← Nat.gcd_rec]
        exact hcd.gcd_eq_one
      have hLd : Nat.Coprime L d := hmd.coprime_dvd_left hLm
      exact hcL (Nat.Coprime.mul_right hLd hLX)
    unfold copLatticeCount
    rw [hemp, card_empty, Nat.cast_zero, abs_zero]
    exact Nat.cast_nonneg _

theorem abel_direct_log_Ioc {Y t X : ℕ} (hY1 : 1 ≤ Y) (hYt : Y ≤ t) (htX : t ≤ X)
    (c : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hpref : ∀ s ∈ Icc Y t, |∑ m ∈ Ioc Y s, c m| ≤ E) :
    |∑ m ∈ Ioc Y t, c m * Real.log (m : ℝ)| ≤ 2 * E * Real.log (X : ℝ) := by
  let S (s : ℕ) : ℝ := ∑ m ∈ Ioc Y s, c m
  let L (s : ℕ) : ℝ := ∑ m ∈ Ioc Y s, c m * Real.log (m : ℝ)
  let D (s : ℕ) : ℝ := S s * Real.log (s : ℝ) - L s
  have hD_bd : ∀ s : ℕ, Y ≤ s → (∀ u ∈ Icc Y s, |S u| ≤ E) →
      |D s| ≤ E * (Real.log (s : ℝ) - Real.log (Y : ℝ)) := by
    intro s hYs
    induction s, hYs using Nat.le_induction with
    | base =>
      intro _
      simp [D, S, L]
    | succ k hYk ih =>
      intro hsub
      have hstep : D (k + 1) - D k =
          S k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
        dsimp [D, S, L]
        rw [sum_Ioc_succ_top hYk, sum_Ioc_succ_top hYk]
        ring
      have h1 : |D k| ≤ E * (Real.log (k : ℝ) - Real.log (Y : ℝ)) :=
        ih (fun u hu => hsub u (Icc_subset_Icc le_rfl (Nat.le_succ k) hu))
      have hSk : |S k| ≤ E := hsub k (mem_Icc.mpr ⟨hYk, Nat.le_succ k⟩)
      have hinc_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (hY1.trans hYk))
          (by exact_mod_cast Nat.le_succ k))
      have h2 : |D (k + 1) - D k| ≤ E * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
        rw [hstep, abs_mul, abs_of_nonneg hinc_nn]
        exact mul_le_mul_of_nonneg_right hSk hinc_nn
      calc |D (k + 1)| = |D k + (D (k + 1) - D k)| := by ring_nf
        _ ≤ |D k| + |D (k + 1) - D k| := abs_add_le _ _
        _ ≤ E * (Real.log (k : ℝ) - Real.log (Y : ℝ)) +
              E * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := add_le_add h1 h2
        _ = E * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (Y : ℝ)) := by ring
  have hDt := hD_bd t hYt hpref
  have hSt : |S t| ≤ E := hpref t (mem_Icc.mpr ⟨hYt, le_rfl⟩)
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
  have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (hY1.trans hYt))
  have hlogt_le : Real.log (t : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (hY1.trans hYt)) (by exact_mod_cast htX)
  have hL_eq : L t = S t * Real.log (t : ℝ) - D t := by dsimp [D]; ring
  change |L t| ≤ _
  rw [hL_eq]
  calc |S t * Real.log (t : ℝ) - D t|
      ≤ |S t * Real.log (t : ℝ)| + |D t| := abs_sub _ _
    _ ≤ E * Real.log (t : ℝ) + E * (Real.log (t : ℝ) - Real.log (Y : ℝ)) := by
        refine add_le_add ?_ hDt
        rw [abs_mul, abs_of_nonneg hlogt_nn]
        exact mul_le_mul_of_nonneg_right hSt hlogt_nn
    _ ≤ 2 * E * Real.log (t : ℝ) := by nlinarith
    _ ≤ 2 * E * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_left hlogt_le (by positivity)

theorem abel_reflected_log_Ioc {Y t X : ℕ} (hYt : Y ≤ t) (htX2 : t ≤ X - 2)
    (c : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hpref : ∀ s ∈ Icc Y t, |∑ m ∈ Ioc Y s, c m| ≤ E) :
    |∑ m ∈ Ioc Y t, c m * Real.log ((X - m : ℕ) : ℝ)| ≤ E * Real.log (X : ℝ) := by
  let a (m : ℕ) : ℝ := if Y < m ∧ m ≤ t then c m else 0
  have heq : (∑ m ∈ Ioc Y t, c m * Real.log ((X - m : ℕ) : ℝ)) =
      ∑ m ∈ Icc 1 (X - 2), a m * Real.log ((X - m : ℕ) : ℝ) := by
    have hset : (Icc 1 (X - 2)).filter (fun m => Y < m ∧ m ≤ t) = Ioc Y t := by
      ext m; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    rw [← hset, sum_filter]
    exact sum_congr rfl fun m _ => by dsimp [a]; split_ifs <;> ring
  rw [heq]
  refine Paper7VaughanMu.abel_reflected_log a hE fun u hu => ?_
  obtain ⟨hu1, _⟩ := mem_Icc.mp hu
  by_cases hYu : u ≤ Y
  · have h0 : (∑ m ∈ Icc 1 u, a m) = 0 :=
      sum_eq_zero fun m hm => by
        have := (mem_Icc.mp hm).2; dsimp [a]; exact if_neg (by omega)
    rw [h0, abs_zero]; exact hE
  · have hgt : Y < u := not_le.mp hYu
    have hset_u : (Icc 1 u).filter (fun m => Y < m ∧ m ≤ t) = Ioc Y (min u t) := by
      ext m; simp only [mem_filter, mem_Icc, mem_Ioc, le_min_iff]; omega
    have hsum_u : (∑ m ∈ Icc 1 u, a m) = ∑ m ∈ Ioc Y (min u t), c m := by
      rw [← hset_u, sum_filter]
    rw [hsum_u]
    exact hpref (min u t) (mem_Icc.mpr ⟨le_min hgt.le hYt, min_le_right u t⟩)

/- ### 3. Direct Multiplicative `plainInv` and `logInv` Local Cancellation Identities -/

def invCop (M L : ℕ) : ℝ :=
  if Nat.Coprime L M then (L : ℝ)⁻¹ else 0

theorem invCop_low_r1 (M Y : ℕ) :
    (∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop M d₀) = logInv M Y := by
  unfold logInv invCop
  rw [sum_filter]
  have hsub : Icc 2 Y ⊆ Icc 1 Y := Icc_subset_Icc (by decide) le_rfl
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun d₀ _ => ?_
    unfold weight
    split_ifs <;> ring
  · intro d₀ hd hnot
    rw [mem_Icc] at hd hnot
    have hd1 : d₀ = 1 := by omega
    subst hd1; simp

theorem invCop_low_gt1_annihilation {M Y X r a₀ : ℕ} {ε : ℝ}
    (hsfr : Squarefree r) (hsfa : Squarefree a₀)
    (hR2 : 2 ≤ Nat.lcm r a₀) (hRX : Nat.lcm r a₀ ≤ X)
    (hYX : Y ≤ X) (hYR : 1 ≤ Y / Nat.lcm r a₀)
    (he : ∀ u ∈ Icc (Y / Nat.lcm r a₀) Y, |plainInv (Nat.lcm r a₀ * M) u| ≤ ε) :
    |∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
      3 * ε * Real.log (X : ℝ) * tau (Nat.lcm r a₀) / ((Nat.lcm r a₀ : ℝ) * (a₀ : ℝ)) := by
  let R := Nat.lcm r a₀
  have hsfR : Squarefree R := squarefree_lcm_of_squarefree hsfr hsfa
  have hR0 : 0 < R := by omega
  have ha₀_pos : 0 < a₀ := Nat.pos_of_ne_zero hsfa.ne_zero
  have ha₀_dvd : a₀ ∣ R := Nat.dvd_lcm_right r a₀
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (he (Y / R) (mem_Icc.mpr ⟨le_rfl, Nat.div_le_self Y R⟩))
  have hl_nn : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  by_cases hcRM : Nat.Coprime R M
  · have hlcm_R : ∀ d₀ : ℕ, Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) = Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2)) := by
      intro d₀
      congr 1
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd
          (dvd_trans (Nat.dvd_lcm_left r a₀) (Nat.dvd_lcm_left R (a₀ ^ 2)))
          (Nat.dvd_lcm_right R (a₀ ^ 2))
      · exact Nat.lcm_dvd
          (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
            (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
          (Nat.dvd_lcm_right r (a₀ ^ 2))
    simp_rw [hlcm_R]
    let f_inv (b : ℕ) : ℝ := if Nat.Coprime b (R * M) then (moebius b : ℝ) / (b : ℝ) else 0
    have hre : (∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2)))) =
        (((R : ℝ) * (a₀ : ℝ))⁻¹) *
          ∑ z ∈ indexes R Y,
            weight (z.2 * z.1) * (if Nat.Coprime z.2 (R * M) then (z.2 : ℝ)⁻¹ else 0) := by
      rw [mul_sum]
      calc (∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2))))
          = ∑ d₀ ∈ (Icc 1 Y).filter Squarefree,
              weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2))) := by
            rw [sum_filter]
            have heq : ∀ d₀,
                (if Squarefree d₀ then weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2))) else 0) =
                weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2))) := by
              intro d₀; split_ifs with hsf
              · rfl
              · simp [weight, moebius_eq_zero_of_not_squarefree hsf]
            simp_rw [heq]
            apply sum_subset (Icc_subset_Icc (by decide) le_rfl)
            intro d₀ hd hnot
            rw [mem_Icc] at hd hnot
            rw [show d₀ = 1 by omega, weight_one, zero_mul]
        _ = ∑ z ∈ (indexes R Y).filter (fun z => Squarefree (z.2 * z.1)),
              (((R : ℝ) * (a₀ : ℝ))⁻¹) *
                (weight (z.2 * z.1) * (if Nat.Coprime z.2 (R * M) then (z.2 : ℝ)⁻¹ else 0)) := by
            refine sum_bij' (fun d₀ _ => splitD R d₀) (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
            · intro d₀ hd₀
              obtain ⟨hm, hs⟩ := mem_filter.mp hd₀
              obtain ⟨hi, he'⟩ := split_mem hR0 hm hs
              exact mem_filter.mpr ⟨hi, by rw [he']; exact hs⟩
            · intro z hz
              obtain ⟨hi, hs⟩ := mem_filter.mp hz
              exact mem_filter.mpr ⟨(merge hi).1, hs⟩
            · exact fun d₀ hd₀ => (split_mem hR0 (mem_filter.mp hd₀).1 (mem_filter.mp hd₀).2).2
            · exact fun _ hz => (merge (mem_filter.mp hz).1).2.1
            · intro d₀ hd₀
              obtain ⟨hm, hs⟩ := mem_filter.mp hd₀
              obtain ⟨hi, he'⟩ := split_mem hR0 hm hs
              obtain ⟨hs_prod, hb_cop, _⟩ := mem_filter.mp hi
              have hR₁_div := (mem_product.mp hs_prod).1
              have hsfb : Squarefree (splitD R d₀).2 :=
                hs.squarefree_of_dvd ⟨(splitD R d₀).1, he'.symm⟩
              have hsf_Rb : Squarefree (R * (splitD R d₀).2) :=
                (Nat.squarefree_mul hb_cop.symm).mpr ⟨hsfR, hsfb⟩
              have ha₀_Rb : a₀ ∣ R * (splitD R d₀).2 := dvd_mul_of_dvd_left ha₀_dvd _
              have hlcm_eq : Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2)) = R * a₀ * (splitD R d₀).2 := by
                conv_lhs => rw [← he']
                rw [← Nat.lcm_assoc, lcm_linear_value hR₁_div hb_cop,
                  lcm_sq_of_squarefree_dvd hsf_Rb ha₀_Rb]
                ring
              rw [hlcm_eq, he']
              unfold invCop
              have hcop_iff : Nat.Coprime (R * a₀ * (splitD R d₀).2) M ↔
                  Nat.Coprime (splitD R d₀).2 (R * M) := by
                rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
                exact ⟨fun ⟨⟨_, _⟩, hbM⟩ => ⟨hb_cop, hbM⟩,
                       fun ⟨_, hbM⟩ => ⟨⟨hcRM, hcRM.coprime_dvd_left ha₀_dvd⟩, hbM⟩⟩
              by_cases hcb : Nat.Coprime (splitD R d₀).2 (R * M)
              · rw [if_pos (hcop_iff.mpr hcb), if_pos hcb]; push_cast; ring
              · rw [if_neg (fun h => hcb (hcop_iff.mp h)), if_neg hcb]; ring
        _ = _ := by
            apply sum_subset (filter_subset _ _)
            intro z _ hnot
            have hns : ¬ Squarefree (z.2 * z.1) := fun hs => hnot (mem_filter.mpr ⟨by assumption, hs⟩)
            simp [weight, moebius_eq_zero_of_not_squarefree hns]
    rw [hre, sum_rows R Y (fun R₁ b =>
      weight (b * R₁) * (if Nat.Coprime b (R * M) then (b : ℝ)⁻¹ else 0))]
    have hpart_eq : ∀ u : ℕ, LogMoment.partialSum f_inv u = plainInv (R * M) u := by
      intro u; unfold LogMoment.partialSum plainInv f_inv
      rw [sum_filter]
    have hrow : ∀ R₁ ∈ R.divisors,
        (∑ b ∈ (Icc 1 (Y / R₁)).filter (fun b => b.Coprime R),
          weight (b * R₁) * (if Nat.Coprime b (R * M) then (b : ℝ)⁻¹ else 0)) =
        -(moebius R₁ : ℝ) *
          (LogMoment.moment f_inv (Y / R₁) +
            LogMoment.partialSum f_inv (Y / R₁) * Real.log (R₁ : ℝ)) := by
      intro R₁ hR₁
      rw [sum_filter, LogMoment.moment, LogMoment.partialSum, sum_mul, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun b hbI => ?_
      have hb1 : 1 ≤ b := (mem_Icc.mp hbI).1
      by_cases hb : b.Coprime R
      · rw [if_pos hb]
        by_cases hcb : Nat.Coprime b (R * M)
        · have hc_bR₁ : b.Coprime R₁ := hb.of_dvd_right (Nat.mem_divisors.mp hR₁).1
          rw [if_pos hcb, weight, isMultiplicative_moebius.map_mul_of_coprime hc_bR₁,
            Int.cast_mul, Nat.cast_mul,
            Real.log_mul (by exact_mod_cast (show b ≠ 0 by omega))
              (by exact_mod_cast (Nat.pos_of_mem_divisors hR₁).ne')]
          dsimp [f_inv]; rw [if_pos hcb]; ring
        · rw [if_neg hcb]; dsimp [f_inv]; rw [if_neg hcb]; ring
      · have hncb : ¬ Nat.Coprime b (R * M) := fun h => hb (Nat.coprime_mul_iff_right.mp h).1
        rw [if_neg hb]; dsimp [f_inv]; rw [if_neg hncb]; ring
    rw [sum_congr rfl hrow]
    have hmu0 : (∑ R₁ ∈ R.divisors, (moebius R₁ : ℝ)) = 0 := by
      have h := GoldbachZfcReduction.sum_moebius_divisors R
      rw [if_neg (by omega : R ≠ 1)] at h
      exact_mod_cast h
    have hshift_eq :
        (∑ R₁ ∈ R.divisors, -(moebius R₁ : ℝ) *
          (LogMoment.moment f_inv (Y / R₁) +
            LogMoment.partialSum f_inv (Y / R₁) * Real.log (R₁ : ℝ))) =
        ∑ R₁ ∈ R.divisors, -(moebius R₁ : ℝ) *
          (LogMoment.moment f_inv (Y / R₁) +
            LogMoment.partialSum f_inv (Y / R₁) * Real.log (R₁ : ℝ) -
            LogMoment.moment f_inv Y) := by
      have hconst : (∑ R₁ ∈ R.divisors, -(moebius R₁ : ℝ) * LogMoment.moment f_inv Y) = 0 := by
        simp_rw [neg_mul]
        rw [sum_neg_distrib, ← sum_mul, hmu0, zero_mul, neg_zero]
      rw [← sub_zero (∑ R₁ ∈ R.divisors, _), ← hconst, ← sum_sub_distrib]
      exact sum_congr rfl fun R₁ _ => by ring
    rw [hshift_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((R : ℝ) * (a₀ : ℝ))⁻¹)]
    have hsum_bd : |∑ R₁ ∈ R.divisors, -(moebius R₁ : ℝ) *
        (LogMoment.moment f_inv (Y / R₁) +
          LogMoment.partialSum f_inv (Y / R₁) * Real.log (R₁ : ℝ) -
          LogMoment.moment f_inv Y)| ≤ tau R * (3 * ε * Real.log (X : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (3 * ε * Real.log (X : ℝ)) fun R₁ hR₁ => ?_).trans ?_
      · have hR₁_le : R₁ ≤ R := Nat.le_of_dvd hR0 (Nat.mem_divisors.mp hR₁).1
        have hR₁_pos : 1 ≤ R₁ := Nat.pos_of_mem_divisors hR₁
        have hYR₁ : Y / R ≤ Y / R₁ := Nat.div_le_div_left hR₁_le hR₁_pos
        have h1 : 1 ≤ Y / R₁ := hYR.trans hYR₁
        have h2 : Y / R₁ ≤ Y := Nat.div_le_self Y R₁
        have hsub_u : ∀ u ∈ Icc (Y / R₁) Y, |LogMoment.partialSum f_inv u| ≤ ε := by
          intro u hu; rw [hpart_eq]; exact he u (Icc_subset_Icc hYR₁ le_rfl hu)
        have hsh := LogMoment.shifted h1 h2 hYX hR₁_pos (hR₁_le.trans hRX) hsub_u
        have hmu : |-(moebius R₁ : ℝ)| ≤ 1 := by rw [abs_neg]; exact_mod_cast abs_moebius_le_one
        rw [abs_mul]
        exact (mul_le_mul hmu hsh (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [nsmul_eq_mul, tau]
    calc (((R : ℝ) * (a₀ : ℝ))⁻¹) * _
        ≤ (((R : ℝ) * (a₀ : ℝ))⁻¹) * (tau R * (3 * ε * Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = 3 * ε * Real.log (X : ℝ) * tau R / ((R : ℝ) * (a₀ : ℝ)) := by ring
  · have hzero : (∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) = 0 := by
      refine sum_eq_zero fun d₀ _ => ?_
      unfold invCop
      have hnc : ¬ Nat.Coprime (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) M := by
        intro hc
        have hR_dvd : R ∣ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
          dvd_trans
            (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
              (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
            (Nat.dvd_lcm_right d₀ _)
        exact hcRM (hc.coprime_dvd_left hR_dvd)
      rw [if_neg hnc, mul_zero]
    rw [hzero, abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hl_nn) (tau_nonneg R)) (by positivity)

theorem lcm_quad_sq_squarefree_eq {R R₁ R₂ a₀ a' b' : ℕ}
    (hsfR : Squarefree R) (ha₀_dvd : a₀ ∣ R)
    (hR₁ : R₁ ∈ R.divisors) (hR₂ : R₂ ∈ R.divisors)
    (ha' : a'.Coprime R) (hb' : b'.Coprime R) :
    Nat.lcm ((a' * R₁) * (b' * R₂)) (Nat.lcm R (a₀ ^ 2)) =
      R * Nat.gcd R₁ R₂ * (a' * b') * (a₀ / Nat.gcd (Nat.gcd R₁ R₂) a₀) := by
  have hR_pos : 0 < R := Nat.pos_of_ne_zero hsfR.ne_zero
  have ha₀_pos : 0 < a₀ := Nat.pos_of_dvd_of_pos ha₀_dvd hR_pos
  let g₁₂ := Nat.gcd R₁ R₂
  have hg₁₂_dvd : g₁₂ ∣ R := dvd_trans (Nat.gcd_dvd_left R₁ R₂) (Nat.mem_divisors.mp hR₁).1
  have hg₁₂_pos : 0 < g₁₂ := Nat.pos_of_dvd_of_pos hg₁₂_dvd hR_pos
  let g₀ := Nat.gcd g₁₂ a₀
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left a₀ hg₁₂_pos
  have hg₀_dvd_a : g₀ ∣ a₀ := Nat.gcd_dvd_right g₁₂ a₀
  have hg₀_dvd_g : g₀ ∣ g₁₂ := Nat.gcd_dvd_left g₁₂ a₀
  let K_mod := R * g₁₂ * (a' * b')
  rw [← Nat.lcm_assoc, lcm_quad_squarefree hsfR hR₁ hR₂ ha' hb']
  obtain ⟨R', hR'⟩ := ha₀_dvd
  have hcop_aR' : Nat.Coprime a₀ R' := Nat.coprime_of_squarefree_mul (hR' ▸ hsfR)
  obtain ⟨g', hg'⟩ := show g₀ ∣ g₁₂ from hg₀_dvd_g
  have hcop_ga : Nat.Coprime g' (a₀ / g₀) := by
    have hc := Nat.coprime_div_gcd_div_gcd hg₀_pos
    rwa [show g₁₂ / g₀ = g' by rw [hg', Nat.mul_div_right g' hg₀_pos]] at hc
  have hcop_g'_a₀ : Nat.Coprime g' a₀ := by
    have hdvd_R : g₀ * g' ∣ a₀ * R' := by rw [← hg', ← hR']; exact hg₁₂_dvd
    have hdvd_div : g' ∣ (a₀ / g₀) * R' := by
      apply Nat.dvd_of_mul_dvd_mul_left hg₀_pos
      rw [← mul_assoc, Nat.mul_div_cancel' hg₀_dvd_a]
      exact hdvd_R
    exact (hcop_aR'.of_dvd_right (hcop_ga.dvd_of_dvd_mul_left hdvd_div)).symm
  have hab_cop_a₀ : Nat.Coprime (a' * b') a₀ :=
    (Nat.coprime_mul_iff_left.mpr ⟨ha', hb'⟩).of_dvd_right ⟨R', hR'⟩
  have hU_cop : Nat.Coprime (R' * g' * (a' * b')) (a₀ ^ 2) :=
    (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_left.mpr ⟨hcop_aR'.symm, hcop_g'_a₀⟩, hab_cop_a₀⟩).pow_right 2
  have hK_eq : K_mod = (R' * g' * (a' * b')) * (a₀ * g₀) := by
    dsimp only [K_mod]; rw [hR', hg']; ring
  have hgcd_K : Nat.gcd K_mod (a₀ ^ 2) = a₀ * g₀ := by
    rw [hK_eq, hU_cop.gcd_mul_left_cancel, sq, Nat.gcd_mul_left, Nat.gcd_eq_left hg₀_dvd_a]
  let k := a₀ / g₀
  have hk_mul : g₀ * k = a₀ := Nat.mul_div_cancel' hg₀_dvd_a
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha₀_pos hg₀_pos)
  have hm := Nat.gcd_mul_lcm K_mod (a₀ ^ 2)
  rw [hgcd_K] at hm
  change (a₀ * g₀) * Nat.lcm K_mod (a₀ ^ 2) = (a₀ * g₀) * (K_mod * k)
  rw [hm, sq]
  calc K_mod * (a₀ * a₀) = K_mod * (a₀ * (g₀ * k)) := by rw [hk_mul]
    _ = (a₀ * g₀) * (K_mod * k) := by ring

theorem plainInv_trivial_bound {m₀ w X : ℕ} (hw : w ≤ X) (hl : 1 ≤ Real.log (X : ℝ)) :
    |plainInv m₀ w| ≤ 2 * Real.log (X : ℝ) := by
  unfold plainInv
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : (∑ n ∈ (Icc 1 w).filter (fun n => Nat.Coprime n m₀), |(moebius n : ℝ) / (n : ℝ)|) ≤
      ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ := by
    refine (sum_le_sum fun n hn => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hmu : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [abs_div, abs_of_pos (by exact_mod_cast hn1 : (0 : ℝ) < n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hmu
  exact h1.trans ((KernelMass.harmonic_le hw).trans (by linarith))

theorem invCop_gammaUV_bound {M U V X r a₀ : ℕ} {ε : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hUX : U ≤ X) (hVX : V ≤ X)
    (hr1 : 1 ≤ r) (ha₀1 : 1 ≤ a₀)
    (hsfr : Squarefree r) (hsfa : Squarefree a₀)
    (hε : 0 ≤ ε)
    (hV_or_U :
      (∀ R₂ ∈ (Nat.lcm r a₀).divisors, |plainInv (Nat.lcm r a₀ * M) (V / R₂)| ≤ ε) ∨
      (∀ R₁ ∈ (Nat.lcm r a₀).divisors, |plainInv (Nat.lcm r a₀ * M) (U / R₁)| ≤ ε)) :
    |∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ *
      invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
      2 * ε * Real.log (X : ℝ) * (tau (Nat.lcm r a₀)) ^ 2 / ((r : ℝ) * (a₀ : ℝ)) := by
  let R := Nat.lcm r a₀
  have hsfR : Squarefree R := squarefree_lcm_of_squarefree hsfr hsfa
  have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
  have ha₀_dvd : a₀ ∣ R := Nat.dvd_lcm_right r a₀
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  by_cases hcRM : Nat.Coprime R M
  · have hlcm_R : ∀ m : ℕ, Nat.lcm m (Nat.lcm r (a₀ ^ 2)) = Nat.lcm m (Nat.lcm R (a₀ ^ 2)) := by
      intro m
      congr 1
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd
          (dvd_trans (Nat.dvd_lcm_left r a₀) (Nat.dvd_lcm_left R (a₀ ^ 2)))
          (Nat.dvd_lcm_right R (a₀ ^ 2))
      · exact Nat.lcm_dvd
          (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
            (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
          (Nat.dvd_lcm_right r (a₀ ^ 2))
    simp_rw [hlcm_R]
    have hstep1 : (∑ d₀ ∈ Icc 1 (U * V),
        gammaUV U V d₀ * invCop M (Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2)))) =
        ∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 V,
          smallMu U a * smallMu V b * invCop M (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2))) := by
      calc (∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ * invCop M (Nat.lcm d₀ (Nat.lcm R (a₀ ^ 2))))
          = ∑ z ∈ (Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal,
              smallMu U z.2.1 * smallMu V z.2.2 * invCop M (Nat.lcm z.1 (Nat.lcm R (a₀ ^ 2))) := by
            simp_rw [gammaUV_apply, sum_mul]
            exact (sum_sigma (s := Icc 1 (U * V)) (t := Nat.divisorsAntidiagonal)
              (f := fun z => smallMu U z.2.1 * smallMu V z.2.2 *
                invCop M (Nat.lcm z.1 (Nat.lcm R (a₀ ^ 2))))).symm
        _ = ∑ z ∈ ((Icc 1 (U * V)).sigma Nat.divisorsAntidiagonal).filter
              (fun z => z.2.1 ≤ U ∧ z.2.2 ≤ V),
              smallMu U z.2.1 * smallMu V z.2.2 * invCop M (Nat.lcm z.1 (Nat.lcm R (a₀ ^ 2))) := by
            symm; apply sum_subset (filter_subset _ _)
            intro z _ hnot; rw [mem_filter] at hnot
            unfold smallMu; rw [VaughanIdentity.low_apply, VaughanIdentity.low_apply]
            by_cases h1 : z.2.1 ≤ U
            · have h2 : ¬ z.2.2 ≤ V := fun h2 => hnot ⟨by assumption, h1, h2⟩
              simp [h1, h2]
            · simp [h1]
        _ = ∑ p ∈ Icc 1 U ×ˢ Icc 1 V,
              smallMu U p.1 * smallMu V p.2 *
                invCop M (Nat.lcm (p.1 * p.2) (Nat.lcm R (a₀ ^ 2))) := by
            refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
            · intro z hz
              obtain ⟨hzD, h1, h2⟩ := mem_filter.mp hz
              obtain ⟨_, hanti⟩ := mem_sigma.mp hzD
              obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
              exact mem_product.mpr
                ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (hmul.symm ▸ Nat.pos_of_ne_zero hne), h1⟩,
                 mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul.symm ▸ Nat.pos_of_ne_zero hne), h2⟩⟩
            · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ (h : p₁ = p₂)
              have hm₁ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₁).1).2).1
              have hm₂ := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp h₂).1).2).1
              dsimp at hm₁ hm₂; subst p₂; rw [← hm₁, ← hm₂]
            · intro p hp
              obtain ⟨haI, hbI⟩ := mem_product.mp hp
              obtain ⟨ha1, haU⟩ := mem_Icc.mp haI
              obtain ⟨hb1, hbV⟩ := mem_Icc.mp hbI
              have hpos := Nat.mul_pos ha1 hb1
              exact ⟨⟨p.1 * p.2, p⟩, mem_filter.mpr ⟨mem_sigma.mpr
                ⟨mem_Icc.mpr ⟨hpos, Nat.mul_le_mul haU hbV⟩,
                 Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, haU, hbV⟩, rfl⟩
            · intro z hz
              have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp hz).1).2).1
              rw [hmul]
        _ = _ := by rw [sum_product]
    rw [hstep1]
    have hre_a : ∀ g : ℕ → ℝ,
        (∑ a ∈ Icc 1 U, smallMu U a * g a) =
          ∑ R₁ ∈ R.divisors, (moebius R₁ : ℝ) *
            ∑ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
              (moebius a' : ℝ) * g (a' * R₁) := by
      intro g
      calc (∑ a ∈ Icc 1 U, smallMu U a * g a)
          = ∑ a ∈ (Icc 1 U).filter Squarefree, (moebius a : ℝ) * g a := by
            rw [sum_filter]
            refine sum_congr rfl fun a ha => ?_
            have haU := (mem_Icc.mp ha).2
            unfold smallMu; rw [VaughanIdentity.low_apply, if_pos haU, intCoe_apply]
            split_ifs with hsf
            · rfl
            · rw [moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero, zero_mul]
        _ = ∑ z ∈ (indexes R U).filter (fun z => Squarefree (z.2 * z.1)),
              (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
            refine sum_bij' (fun a _ => splitD R a) (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
            · intro a ha
              obtain ⟨hm, hs⟩ := mem_filter.mp ha
              obtain ⟨hi, he⟩ := split_mem hR1 hm hs
              exact mem_filter.mpr ⟨hi, by rw [he]; exact hs⟩
            · intro z hz
              obtain ⟨hi, hs⟩ := mem_filter.mp hz
              exact mem_filter.mpr ⟨(merge hi).1, hs⟩
            · exact fun a ha => (split_mem hR1 (mem_filter.mp ha).1 (mem_filter.mp ha).2).2
            · exact fun _ hz => (merge (mem_filter.mp hz).1).2.1
            · intro a ha
              rw [(split_mem hR1 (mem_filter.mp ha).1 (mem_filter.mp ha).2).2]
        _ = ∑ z ∈ indexes R U, (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
            apply sum_subset (filter_subset _ _)
            intro z _ hnot
            have hns : ¬ Squarefree (z.2 * z.1) := fun hs => hnot (mem_filter.mpr ⟨by assumption, hs⟩)
            rw [moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_mul]
        _ = _ := by
            rw [sum_rows R U (fun R₁ a' => (moebius (a' * R₁) : ℝ) * g (a' * R₁))]
            refine sum_congr rfl fun R₁ hR₁ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun a' ha' => ?_
            have hc : a'.Coprime R₁ :=
              (mem_filter.mp ha').2.of_dvd_right (Nat.mem_divisors.mp hR₁).1
            rw [isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
            ring
    have hre_b : ∀ g : ℕ → ℝ,
        (∑ b ∈ Icc 1 V, smallMu V b * g b) =
          ∑ R₂ ∈ R.divisors, (moebius R₂ : ℝ) *
            ∑ b' ∈ (Icc 1 (V / R₂)).filter (fun b' => b'.Coprime R),
              (moebius b' : ℝ) * g (b' * R₂) := by
      intro g
      calc (∑ b ∈ Icc 1 V, smallMu V b * g b)
          = ∑ b ∈ (Icc 1 V).filter Squarefree, (moebius b : ℝ) * g b := by
            rw [sum_filter]
            refine sum_congr rfl fun b hb => ?_
            have hbV := (mem_Icc.mp hb).2
            unfold smallMu; rw [VaughanIdentity.low_apply, if_pos hbV, intCoe_apply]
            split_ifs with hsf
            · rfl
            · rw [moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero, zero_mul]
        _ = ∑ z ∈ (indexes R V).filter (fun z => Squarefree (z.2 * z.1)),
              (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
            refine sum_bij' (fun b _ => splitD R b) (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
            · intro b hb
              obtain ⟨hm, hs⟩ := mem_filter.mp hb
              obtain ⟨hi, he⟩ := split_mem hR1 hm hs
              exact mem_filter.mpr ⟨hi, by rw [he]; exact hs⟩
            · intro z hz
              obtain ⟨hi, hs⟩ := mem_filter.mp hz
              exact mem_filter.mpr ⟨(merge hi).1, hs⟩
            · exact fun b hb => (split_mem hR1 (mem_filter.mp hb).1 (mem_filter.mp hb).2).2
            · exact fun _ hz => (merge (mem_filter.mp hz).1).2.1
            · intro b hb
              rw [(split_mem hR1 (mem_filter.mp hb).1 (mem_filter.mp hb).2).2]
        _ = ∑ z ∈ indexes R V, (moebius (z.2 * z.1) : ℝ) * g (z.2 * z.1) := by
            apply sum_subset (filter_subset _ _)
            intro z _ hnot
            have hns : ¬ Squarefree (z.2 * z.1) := fun hs => hnot (mem_filter.mpr ⟨by assumption, hs⟩)
            rw [moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_mul]
        _ = _ := by
            rw [sum_rows R V (fun R₂ b' => (moebius (b' * R₂) : ℝ) * g (b' * R₂))]
            refine sum_congr rfl fun R₂ hR₂ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun b' hb' => ?_
            have hc : b'.Coprime R₂ :=
              (mem_filter.mp hb').2.of_dvd_right (Nat.mem_divisors.mp hR₂).1
            rw [isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
            ring
    have hfactor :
        (∑ a ∈ Icc 1 U, ∑ b ∈ Icc 1 V,
          smallMu U a * smallMu V b * invCop M (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2)))) =
        ∑ R₁ ∈ R.divisors, ∑ R₂ ∈ R.divisors,
          (moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
            ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) /
              ((R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ))) *
            plainInv (R * M) (U / R₁) * plainInv (R * M) (V / R₂) := by
      have ha_pull : ∀ a ∈ Icc 1 U,
          (∑ b ∈ Icc 1 V, smallMu U a * smallMu V b *
            invCop M (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2)))) =
          smallMu U a * ∑ b ∈ Icc 1 V, smallMu V b *
            invCop M (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2))) := by
        intro a _; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [sum_congr rfl ha_pull,
        hre_a (fun a => ∑ b ∈ Icc 1 V, smallMu V b *
          invCop M (Nat.lcm (a * b) (Nat.lcm R (a₀ ^ 2))))]
      refine sum_congr rfl fun R₁ hR₁ => ?_
      have hb_exp : ∀ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
          (moebius a' : ℝ) * (∑ b ∈ Icc 1 V, smallMu V b *
            invCop M (Nat.lcm ((a' * R₁) * b) (Nat.lcm R (a₀ ^ 2)))) =
          ∑ R₂ ∈ R.divisors, (moebius R₂ : ℝ) *
            (((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) /
              ((R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ))) *
              ((if Nat.Coprime a' (R * M) then (moebius a' : ℝ) / (a' : ℝ) else 0) *
                plainInv (R * M) (V / R₂))) := by
        intro a' ha'
        obtain ⟨ha'I, ha'R⟩ := mem_filter.mp ha'
        have ha'1 : 1 ≤ a' := (mem_Icc.mp ha'I).1
        rw [hre_b (fun b => invCop M (Nat.lcm ((a' * R₁) * b) (Nat.lcm R (a₀ ^ 2)))), mul_sum]
        refine sum_congr rfl fun R₂ hR₂ => ?_
        let g₁₂ := Nat.gcd R₁ R₂
        let g₀ := Nat.gcd g₁₂ a₀
        let k := a₀ / g₀
        have hg₁₂_dvd : g₁₂ ∣ R := dvd_trans (Nat.gcd_dvd_left R₁ R₂) (Nat.mem_divisors.mp hR₁).1
        have hg₁₂_pos : 0 < g₁₂ := Nat.pos_of_dvd_of_pos hg₁₂_dvd hR1
        have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left a₀ hg₁₂_pos
        have hg₀_dvd_a : g₀ ∣ a₀ := Nat.gcd_dvd_right g₁₂ a₀
        have hk_dvd_R : k ∣ R := dvd_trans ⟨g₀, by rw [mul_comm, Nat.mul_div_cancel' hg₀_dvd_a]⟩ ha₀_dvd
        have hk_real : (k : ℝ) = (a₀ : ℝ) / (g₀ : ℝ) := by
          have hc : (g₀ : ℝ) * (k : ℝ) = (a₀ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hg₀_dvd_a
          have hg0_ne : (g₀ : ℝ) ≠ 0 := by exact_mod_cast hg₀_pos.ne'
          field_simp [hg0_ne]; linarith
        have hinner_b :
            (∑ b' ∈ (Icc 1 (V / R₂)).filter (fun b' => b'.Coprime R),
              (moebius b' : ℝ) * invCop M (Nat.lcm ((a' * R₁) * (b' * R₂)) (Nat.lcm R (a₀ ^ 2)))) =
            ((g₀ : ℝ) / ((R : ℝ) * (a₀ : ℝ) * (g₁₂ : ℝ))) *
              (if Nat.Coprime a' M then (a' : ℝ)⁻¹ else 0) *
              plainInv (R * M) (V / R₂) := by
          unfold plainInv
          have hfilt_b : (Icc 1 (V / R₂)).filter (fun b' => Nat.Coprime b' (R * M)) =
              ((Icc 1 (V / R₂)).filter (fun b' => b'.Coprime R)).filter (fun b' => b'.Coprime M) := by
            ext b'; simp only [mem_filter, Nat.coprime_mul_iff_right]; tauto
          conv_rhs => rw [hfilt_b, sum_filter, mul_sum]
          refine sum_congr rfl fun b' hb' => ?_
          obtain ⟨hb'I, hb'R⟩ := mem_filter.mp hb'
          have hb'1 : 1 ≤ b' := (mem_Icc.mp hb'I).1
          rw [lcm_quad_sq_squarefree_eq hsfR ha₀_dvd hR₁ hR₂ ha'R hb'R]
          change (moebius b' : ℝ) * invCop M (R * g₁₂ * (a' * b') * k) = _
          unfold invCop
          have hcop_L : Nat.Coprime (R * g₁₂ * (a' * b') * k) M ↔
              Nat.Coprime a' M ∧ Nat.Coprime b' M := by
            simp only [Nat.coprime_mul_iff_left]
            exact ⟨fun ⟨⟨⟨_, _⟩, haM, hbM⟩, _⟩ => ⟨haM, hbM⟩,
                   fun ⟨haM, hbM⟩ =>
                     ⟨⟨⟨hcRM, hcRM.coprime_dvd_left hg₁₂_dvd⟩, haM, hbM⟩,
                      hcRM.coprime_dvd_left hk_dvd_R⟩⟩
          by_cases haM : Nat.Coprime a' M
          · by_cases hbM : Nat.Coprime b' M
            · rw [if_pos (hcop_L.mpr ⟨haM, hbM⟩), if_pos haM, if_pos hbM]
              push_cast
              rw [hk_real]
              have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
              have hg12_ne : (g₁₂ : ℝ) ≠ 0 := by exact_mod_cast hg₁₂_pos.ne'
              have hg0_ne : (g₀ : ℝ) ≠ 0 := by exact_mod_cast hg₀_pos.ne'
              have ha0_ne : (a₀ : ℝ) ≠ 0 := by exact_mod_cast (show a₀ ≠ 0 by omega)
              have ha'_ne : (a' : ℝ) ≠ 0 := by exact_mod_cast (show a' ≠ 0 by omega)
              have hb'_ne : (b' : ℝ) ≠ 0 := by exact_mod_cast (show b' ≠ 0 by omega)
              field_simp [hR_ne, hg12_ne, hg0_ne, ha0_ne, ha'_ne, hb'_ne]; ring
            · rw [if_neg (fun h => hbM (hcop_L.mp h).2), if_neg hbM]; ring
          · rw [if_neg (fun h => haM (hcop_L.mp h).1), if_neg haM]; ring
        rw [← mul_assoc, mul_comm (moebius a' : ℝ) (moebius R₂ : ℝ), mul_assoc, hinner_b]
        have ha_iff : Nat.Coprime a' (R * M) ↔ Nat.Coprime a' M :=
          ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,
           fun h => Nat.coprime_mul_iff_right.mpr ⟨ha'R, h⟩⟩
        by_cases haM : Nat.Coprime a' M
        · rw [if_pos (ha_iff.mpr haM), if_pos haM]; dsimp [g₁₂, g₀]; ring
        · rw [if_neg (fun h => haM (ha_iff.mp h)), if_neg haM]; ring
      rw [sum_congr rfl hb_exp, sum_comm, mul_sum]
      refine sum_congr rfl fun R₂ _ => ?_
      have hplain_a : (∑ a' ∈ (Icc 1 (U / R₁)).filter (fun a' => a'.Coprime R),
          (if Nat.Coprime a' (R * M) then (moebius a' : ℝ) / (a' : ℝ) else 0)) =
          plainInv (R * M) (U / R₁) := by
        unfold plainInv
        rw [sum_filter, sum_filter]
        refine sum_congr rfl fun a' _ => ?_
        by_cases hc : Nat.Coprime a' (R * M)
        · rw [if_pos (Nat.coprime_mul_iff_right.mp hc).1, if_pos hc]
        · by_cases haR : a'.Coprime R <;> simp [hc, haR]
      rw [← hplain_a]
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun a' _ => by ring
    rw [hfactor]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper_R1 : ∀ R₁ ∈ R.divisors,
        |∑ R₂ ∈ R.divisors,
          (moebius R₁ : ℝ) * (moebius R₂ : ℝ) *
            ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) /
              ((R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ))) *
            plainInv (R * M) (U / R₁) * plainInv (R * M) (V / R₂)| ≤
        tau R * (2 * ε * Real.log (X : ℝ) / ((r : ℝ) * (a₀ : ℝ))) := by
      intro R₁ hR₁
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ (2 * ε * Real.log (X : ℝ) / ((r : ℝ) * (a₀ : ℝ))) fun R₂ hR₂ => ?_).trans ?_
      · have hmu1 : |(moebius R₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        have hmu2 : |(moebius R₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        have hg₁₂_pos : 0 < Nat.gcd R₁ R₂ :=
          Nat.gcd_pos_of_pos_left R₂ (Nat.pos_of_mem_divisors hR₁)
        have hg₀_le : (Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) ≤ (Nat.gcd R₁ R₂ : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hg₁₂_pos (Nat.gcd_dvd_left _ _)
        have hr_le_R : (r : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hR1 (Nat.dvd_lcm_left r a₀)
        have hrat_le : (Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) /
            ((R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ)) ≤
            1 / ((r : ℝ) * (a₀ : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          calc (Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) * ((r : ℝ) * (a₀ : ℝ))
              ≤ (Nat.gcd R₁ R₂ : ℝ) * ((R : ℝ) * (a₀ : ℝ)) :=
                mul_le_mul hg₀_le (mul_le_mul_of_nonneg_right hr_le_R (Nat.cast_nonneg a₀))
                  (by positivity) (Nat.cast_nonneg _)
            _ = (R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ) := by ring
        have hprod_plain : |plainInv (R * M) (U / R₁)| * |plainInv (R * M) (V / R₂)| ≤
            2 * ε * Real.log (X : ℝ) := by
          rcases hV_or_U with hV | hU
          · calc |plainInv (R * M) (U / R₁)| * |plainInv (R * M) (V / R₂)|
                ≤ (2 * Real.log (X : ℝ)) * ε :=
                  mul_le_mul (plainInv_trivial_bound ((Nat.div_le_self U R₁).trans hUX) hl)
                    (hV R₂ hR₂) (abs_nonneg _) (by positivity)
              _ = 2 * ε * Real.log (X : ℝ) := by ring
          · calc |plainInv (R * M) (U / R₁)| * |plainInv (R * M) (V / R₂)|
                ≤ ε * (2 * Real.log (X : ℝ)) :=
                  mul_le_mul (hU R₁ hR₁)
                    (plainInv_trivial_bound ((Nat.div_le_self V R₂).trans hVX) hl)
                    (abs_nonneg _) hε
              _ = 2 * ε * Real.log (X : ℝ) := by ring
        have hrat_nn : 0 ≤ (Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) /
            ((R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ)) := by positivity
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hrat_nn]
        calc |(moebius R₁ : ℝ)| * |(moebius R₂ : ℝ)| *
                ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / ((R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ))) *
                |plainInv (R * M) (U / R₁)| * |plainInv (R * M) (V / R₂)|
            = (|(moebius R₁ : ℝ)| * |(moebius R₂ : ℝ)|) *
                ((Nat.gcd (Nat.gcd R₁ R₂) a₀ : ℝ) / ((R : ℝ) * (a₀ : ℝ) * (Nat.gcd R₁ R₂ : ℝ))) *
                (|plainInv (R * M) (U / R₁)| * |plainInv (R * M) (V / R₂)|) := by ring
          _ ≤ 1 * (1 / ((r : ℝ) * (a₀ : ℝ))) * (2 * ε * Real.log (X : ℝ)) :=
              mul_le_mul
                (mul_le_mul (mul_le_one₀ hmu1 (abs_nonneg _) hmu2) hrat_le (by positivity) zero_le_one)
                hprod_plain (by positivity) (by positivity)
          _ = 2 * ε * Real.log (X : ℝ) / ((r : ℝ) * (a₀ : ℝ)) := by ring
      · rw [nsmul_eq_mul, tau]
    refine (sum_le_card_nsmul _ _ _ hper_R1).trans ?_
    rw [nsmul_eq_mul, tau]
    exact le_of_eq (by ring)
  · have hzero : (∑ d₀ ∈ Icc 1 (U * V),
        gammaUV U V d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) = 0 := by
      refine sum_eq_zero fun d₀ _ => ?_
      unfold invCop
      have hnc : ¬ Nat.Coprime (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) M := by
        intro hc
        have hR_dvd : R ∣ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
          dvd_trans
            (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
              (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
            (Nat.dvd_lcm_right d₀ _)
        exact hcRM (hc.coprime_dvd_left hR_dvd)
      rw [if_neg hnc, mul_zero]
    rw [hzero, abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hlog_pos.le)
      (sq_nonneg _)) (by positivity)

/- ### 4. Master Per-Modulus Composite `K_UVY` Progression Annihilation -/

def K_right_sieved (T U V Y Z₀ : ℕ) (ρ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (if Squarefree m then boundedSqPresieve T ρ m * vonMangoldt m else 0) +
  (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) *
    boundedSqPresieve T ρ m * (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ))

theorem K_UVY_sieved_diff_eq {T U V Y Z₀ m : ℕ}
    (hUY : U ≤ Y) (hVY : V ≤ Y) (hYm : Y < m) (ρ : ℕ → ℝ) :
    (if Squarefree m then boundedSqPresieve T ρ m * K_UVY U V Y m else 0) -
      K_right_sieved T U V Y Z₀ ρ m =
    ((if Squarefree m then (1 : ℝ) else 0) -
      ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) *
      boundedSqPresieve T ρ m * (-WeightedPan.low m Y + muTypeI U V m * Real.log (m : ℝ)) := by
  unfold K_right_sieved
  rw [K_UVY_gt_Y_eq hUY hVY hYm]
  by_cases hsf : Squarefree m
  · simp [hsf]; ring
  · simp [hsf]

theorem proper_prime_powers_and_factors_sum_le {X : ℕ} (hx1 : 1 ≤ X) (hl : 1 ≤ Real.log (X : ℝ)) :
    (∑ m ∈ (Icc 1 X).filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m X)), vonMangoldt m) ≤
      (2 * (Nat.sqrt X : ℝ) + 1) * Real.log (X : ℝ) := by
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  let D_sq := Icc 1 (Nat.sqrt X)
  let P_prop := D_sq.image (fun y => y ^ 2) ∪ D_sq.image (fun y => y ^ 2 * y.minFac)
  have hP_card : (P_prop.card : ℝ) ≤ 2 * (Nat.sqrt X : ℝ) := by
    have hnat : P_prop.card ≤ 2 * Nat.sqrt X := by
      dsimp [P_prop]
      refine (card_union_le _ _).trans ?_
      refine (Nat.add_le_add card_image_le card_image_le).trans ?_
      simp [D_sq, Nat.card_Icc, two_mul]
    exact_mod_cast hnat
  have hsplit : (∑ m ∈ (Icc 1 X).filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m X)), vonMangoldt m) ≤
      (∑ m ∈ P_prop, Real.log (X : ℝ)) + ∑ p ∈ X.primeFactors, Real.log (p : ℝ) := by
    have hsub : (∑ m ∈ (Icc 1 X).filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m X)), vonMangoldt m) =
        ∑ m ∈ (Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ (Squarefree m ∧ Nat.Coprime m X)),
          vonMangoldt m := by
      symm; apply sum_subset (fun m hm => mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.2⟩)
      intro m hm hnot
      rw [mem_filter] at hm hnot
      have hnpp : ¬ IsPrimePow m := fun hpp => hnot ⟨hm.1, hpp, hm.2⟩
      exact vonMangoldt_eq_zero_iff.mpr hnpp
    rw [hsub]
    let S_all := (Icc 1 X).filter (fun m => IsPrimePow m ∧ ¬ (Squarefree m ∧ Nat.Coprime m X))
    have hpart_le : ∀ m ∈ S_all,
        vonMangoldt m ≤
          (if m ∈ P_prop then Real.log (X : ℝ) else 0) +
          (if m ∈ X.primeFactors then Real.log (m : ℝ) else 0) := by
      intro m hm
      obtain ⟨hI, hpp, hbad⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmX⟩ := mem_Icc.mp hI
      obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff m).mp hpp
      by_cases hk1 : k = 1
      · rw [hk1, pow_one] at hpk
        have hpr : m.Prime := hpk ▸ hp
        have hnc : ¬ Nat.Coprime m X := fun hc => hbad ⟨hpr.squarefree, hc⟩
        have hdvdX : m ∣ X := by
          by_contra hnd; exact hnc (hpr.coprime_iff_not_dvd.mpr hnd)
        have hmem_pf : m ∈ X.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpr, hdvdX, by omega⟩
        rw [if_pos hmem_pf, vonMangoldt_apply_prime hpr]
        split_ifs <;> linarith
      · have hk2 : 2 ≤ k := by omega
        have hmem_P : m ∈ P_prop := by
          let j := k / 2
          have hj0 : j ≠ 0 := by dsimp [j]; omega
          have hpj : p ^ j ∈ D_sq := by
            rw [mem_Icc, Nat.le_sqrt', ← pow_mul]
            refine ⟨pow_pos hp.pos j, ?_⟩
            exact (Nat.pow_le_pow_right hp.pos (by dsimp [j]; omega : j * 2 ≤ k)).trans (hpk.le.trans hmX)
          by_cases hev : k = j * 2
          · exact mem_union_left _ (mem_image.mpr ⟨p ^ j, hpj, by rw [← pow_mul, ← hev, hpk]⟩)
          · refine mem_union_right _ (mem_image.mpr ⟨p ^ j, hpj, ?_⟩)
            have hodd : k = j * 2 + 1 := by dsimp [j] at *; omega
            rw [Nat.pow_minFac hj0, hp.minFac_eq, ← pow_mul, ← pow_succ, ← hodd, hpk]
        rw [if_pos hmem_P]
        have hL : vonMangoldt m ≤ Real.log (X : ℝ) :=
          vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX))
        have hnn : 0 ≤ if m ∈ X.primeFactors then Real.log (m : ℝ) else 0 := by
          split_ifs
          · exact Real.log_nonneg (by exact_mod_cast hm1)
          · exact le_rfl
        linarith
    refine (sum_le_sum hpart_le).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun m hm => (mem_filter.mp hm).2) (fun _ _ _ => hlog_pos.le)
    · rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun m hm => (mem_filter.mp hm).2)
        (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  have hpf_log : (∑ p ∈ X.primeFactors, Real.log (p : ℝ)) ≤ Real.log (X : ℝ) := by
    have hne : ∀ p ∈ X.primeFactors, (p : ℝ) ≠ 0 :=
      fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod X.primeFactors (fun p : ℕ => (p : ℝ)) hne, ← Nat.cast_prod]
    have hpos_pr : 0 < ∏ p ∈ X.primeFactors, p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hpos_pr)
      (by exact_mod_cast Nat.le_of_dvd hx1 (Nat.prod_primeFactors_dvd X))
  refine hsplit.trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc (P_prop.card : ℝ) * Real.log (X : ℝ) + ∑ p ∈ X.primeFactors, Real.log (p : ℝ)
      ≤ (2 * (Nat.sqrt X : ℝ)) * Real.log (X : ℝ) + Real.log (X : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right hP_card hlog_pos.le) hpf_log
    _ = (2 * (Nat.sqrt X : ℝ) + 1) * Real.log (X : ℝ) := by ring

/-- Master per-modulus composite `K_UVY` progression cancellation across `(Y, t]` (`t ≤ X - 1`),
    uniform over all `t ∈ Icc Y (X - 1)`. -/
theorem per_modulus_composite_K_UVY_bound
    {X T U V Y Z₀ d t : ℕ} {ε_log ε_plain : ℝ}
    (hx1 : 1 ≤ X) (hl : 1 ≤ Real.log (X : ℝ))
    (hT1 : 1 ≤ T) (hTY : T ≤ Y)
    (hUV_Y : U * V ≤ Y) (hUX : U ≤ X) (hVX : V ≤ X) (hYX : Y ≤ X)
    (hY1 : 1 ≤ Y) (hYt : Y ≤ t) (htX1 : t ≤ X - 1)
    (hZ1 : 1 ≤ Z₀) (hTTZ_X : T * T * Z₀ ≤ X)
    (hYTZ : 1 ≤ Y / (T * T * Z₀))
    (hd1 : 1 ≤ d) (hdX : d ≤ X) (hcd : Nat.Coprime d X)
    (ρ : ℕ → ℝ) (hρ1 : ρ 1 = 1)
    (hρ_sf : ∀ u, ¬ Squarefree u → ρ u = 0)
    (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1)
    (hε_log : 0 ≤ ε_log) (hε_plain : 0 ≤ ε_plain)
    (hlogInv : |logInv (d * X) Y - ((d * X : ℕ) : ℝ) / ((d * X).totient : ℝ)| ≤ ε_log)
    (hplain_Y : ∀ R ∈ Icc 2 (T * T * Z₀), ∀ u ∈ Icc (Y / R) Y,
      |plainInv (R * (d * X)) u| ≤ ε_plain)
    (hplain_V : ∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₂ ∈ R.divisors,
      |plainInv (R * (d * X)) (V / R₂)| ≤ ε_plain) :
    |∑ m ∈ (Ioc Y t).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X),
      K_right_sieved T U V Y Z₀ ρ m| ≤
      2 * fullProgErr X d +
      ((X : ℝ) / (d : ℝ)) * (ε_log + 8 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 22) +
      3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) +
      144 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7 := by
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have htX : t ≤ X := htX1.trans (Nat.sub_le X 1)
  have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_X
  have hZ_X : Z₀ ≤ X := (Nat.le_mul_of_pos_left Z₀ (Nat.mul_pos hT1 hT1)).trans hTTZ_X
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  let W := boundedSqPresieve T ρ
  let S_dom := (Ioc Y t).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X)
  let S_lam : ℝ := ∑ m ∈ S_dom, if Squarefree m then W m * vonMangoldt m else 0
  let S_low : ℝ := -∑ m ∈ S_dom,
    (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) * W m * WeightedPan.low m Y
  let S_I : ℝ := ∑ m ∈ S_dom,
    (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) *
      W m * muTypeI U V m * Real.log (m : ℝ)
  have hsplit3 : (∑ m ∈ S_dom, K_right_sieved T U V Y Z₀ ρ m) = S_lam + S_low + S_I := by
    dsimp [S_lam, S_low, S_I]; unfold K_right_sieved
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [hsplit3]
  -- 1. `S_lam` equals `((t - Y) : ℝ) * localFactor X d` up to `2 * fullProgErr X d + 3 √X log X`
  have hlam_approx : |S_lam - ((t - Y : ℕ) : ℝ) * localFactor X d| ≤
      2 * fullProgErr X d + 3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) := by
    let S_prog := (Ioc Y t).filter (fun m => Nat.ModEq d m X)
    have hdiff_lam : (∑ m ∈ S_prog, vonMangoldt m) - S_lam =
        ∑ m ∈ S_prog.filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m X)), vonMangoldt m := by
      dsimp [S_lam, S_dom, S_prog]
      simp only [sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun m hm => ?_
      have hYm : Y < m := (mem_Ioc.mp hm).1
      by_cases hmd : Nat.ModEq d m X
      · by_cases hcm : Nat.Coprime m X
        · by_cases hsf : Squarefree m
          · rw [if_pos hmd, if_pos ⟨hmd, hcm⟩, if_pos hsf,
              if_neg (not_not.mpr ⟨hsf, hcm⟩)]
            by_cases hpr : m.Prime
            · have hW1 : W m = 1 :=
                presieve_rough_eq_one hT1 hpr.pos ρ hρ1 fun p hp hpT hdvd => by
                  have heq := (hpr.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
                  omega
              rw [hW1, one_mul, sub_self]; simp [hmd]
            · have hnpp : ¬ IsPrimePow m := fun hpp =>
                hpr (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf, hpp⟩)
              rw [vonMangoldt_eq_zero_iff.mpr hnpp, mul_zero, sub_self]; simp [hmd]
          · simp [hmd, hcm, hsf]
        · simp [hmd, hcm]
      · simp [hmd]
    have hpp_le : |(∑ m ∈ S_prog, vonMangoldt m) - S_lam| ≤
        3 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) := by
      rw [hdiff_lam, abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
      have hsub_X : S_prog.filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m X)) ⊆
          (Icc 1 X).filter (fun m => ¬ (Squarefree m ∧ Nat.Coprime m X)) := by
        intro m hm
        obtain ⟨hsp, hnb⟩ := mem_filter.mp hm
        obtain ⟨hIo, _⟩ := mem_filter.mp hsp
        obtain ⟨hYm, hmt⟩ := mem_Ioc.mp hIo
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hmt.trans htX⟩, hnb⟩
      have h1 := (sum_le_sum_of_subset_of_nonneg hsub_X (fun _ _ _ => vonMangoldt_nonneg)).trans
        (proper_prime_powers_and_factors_sum_le hx1 hl)
      have hsq1 : (1 : ℝ) ≤ (Nat.sqrt X : ℝ) := by
        exact_mod_cast Nat.sqrt_pos.mpr hx1
      nlinarith
    have hbv := interval_vonMangoldt_prog_approx hl hd1 hdX hcd hYt htX
    rw [abs_sub_comm] at hpp_le
    exact (abs_sub_le S_lam (∑ m ∈ S_prog, vonMangoldt m) _).trans
      ((add_le_add hpp_le hbv).trans_eq (by ring))
  -- Common divisor moment bounds for `(r, a₀)`
  have hr_tau2 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) ≤
      16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    have hHT : H (T * T) ≤ 2 * Real.log (X : ℝ) := (hmono hTT_X).trans hHX
    calc (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2)
        ≤ ((T * T : ℕ) : ℝ) * (H (T * T)) ^ 4 := tau_pow_sum 2 (T * T)
      _ ≤ ((T * T : ℕ) : ℝ) * (2 * Real.log (X : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) hHT 4) (Nat.cast_nonneg _)
      _ = 16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 := by ring
  have hr_inv3 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8 := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))).trans ?_
    exact (tau_pow_inv_sum 3 X).trans
      ((pow_le_pow_left₀ (hpos X) hHX 8).trans_eq (mul_pow 2 _ 8))
  have hr_inv4 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 16 * (Real.log (X : ℝ)) ^ 16 := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 4) (by positivity))).trans ?_
    exact (tau_pow_inv_sum 4 X).trans
      ((pow_le_pow_left₀ (hpos X) hHX 16).trans_eq (mul_pow 2 _ 16))
  have ha_inv1 : (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
      (fun _ _ _ => mul_nonneg (tau_nonneg _) (by positivity))).trans ?_
    simpa using ((tau_pow_inv_sum 1 X).trans
      ((pow_le_pow_left₀ (hpos X) hHX 2).trans_eq (mul_pow 2 _ 2)))
  have ha_inv2 : (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 4 := by
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 2) (by positivity))).trans ?_
    exact (tau_pow_inv_sum 2 X).trans
      ((pow_le_pow_left₀ (hpos X) hHX 4).trans_eq (mul_pow 2 _ 4))
  -- 2. `S_low` equals `-((t - Y) : ℝ) * localFactor X d` up to main + remainder bounds
  have hlow_approx : |S_low + ((t - Y : ℕ) : ℝ) * localFactor X d| ≤
      ((X : ℝ) / (d : ℝ)) *
        (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) +
      16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
    have hfub_low : S_low =
        -∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 Y, weight d₀ *
              (copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y t : ℝ) := by
      dsimp [S_low, S_dom, W]
      congr 1
      have hpt_m : ∀ m ∈ (Ioc Y t).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X),
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ m * WeightedPan.low m Y =
          ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₀ ∈ Icc 2 Y,
            if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m then
              selbergLambda T ρ r * ((moebius a₀ : ℝ) * weight d₀)
            else 0 := by
        intro m hm
        have hgtY : Y < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
        have hm0 : 0 < m := by omega
        rw [presieve_divisor_expansion hm0 ρ]
        have hset_r : m.divisors.filter (fun r => r ≤ T * T) =
            (Icc 1 (T * T)).filter (fun r => r ∣ m) := by
          ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                 fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
        rw [hset_r, sum_filter]; unfold WeightedPan.low
        rw [mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun a₀ _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun d₀ _ => ?_
        simp only [Nat.lcm_dvd_iff]
        by_cases hr : r ∣ m <;> by_cases ha : a₀ ^ 2 ∣ m <;> by_cases hd₀ : d₀ ∣ m <;>
          simp [hr, ha, hd₀]
      rw [sum_congr rfl hpt_m, sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a₀ _ => ?_
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_congr rfl fun d₀ _ => ?_
      unfold copLatticeCount
      have hcard_eq : (((Ioc Y t).filter
          (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m)).card : ℝ) =
          ∑ m ∈ (Ioc Y t).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X),
            if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m then (1 : ℝ) else 0 := by
        rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext m; simp only [mem_filter]; tauto
      rw [hcard_eq, mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun m _ => by split_ifs <;> ring
    let dens : ℝ := (((t - Y : ℕ) : ℝ) / (d : ℝ)) * ((X.totient : ℝ) / (X : ℝ))
    have hdens_nn : 0 ≤ dens := by dsimp [dens]; positivity
    have hdens_le : dens ≤ (X : ℝ) / (d : ℝ) := by
      dsimp [dens]
      have h1 : ((t - Y : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.sub_le t Y).trans htX
      have h2 : (X.totient : ℝ) / (X : ℝ) ≤ 1 :=
        (div_le_one hXp).mpr (by exact_mod_cast Nat.totient_le X)
      calc (((t - Y : ℕ) : ℝ) / (d : ℝ)) * ((X.totient : ℝ) / (X : ℝ))
          ≤ ((X : ℝ) / (d : ℝ)) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right h1 hd_pos.le) h2 (by positivity) (by positivity)
        _ = (X : ℝ) / (d : ℝ) := mul_one _
    let Main_low : ℝ := -dens * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))
    have hrem_low : |S_low - Main_low| ≤
        16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
      rw [hfub_low]
      dsimp [Main_low]
      have hrew : (-∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 Y, weight d₀ *
              (copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y t : ℝ)) -
          (-dens * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
          -∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ *
                ((copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y t : ℝ) -
                  dens * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) := by
        simp only [neg_mul, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₀ _ => by ring
      rw [hrew, abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hper_r : ∀ r ∈ Icc 1 (T * T),
          |selbergLambda T ρ r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 Y, weight d₀ *
              ((copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y t : ℝ) -
                dens * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))))| ≤
          (tau r) ^ 2 * ((Z₀ : ℝ) * ((Y : ℝ) * Real.log (X : ℝ) * ((exceptional X).card : ℝ))) := by
        intro r hr
        have hr1 := (mem_Icc.mp hr).1
        have hlam := selbergLambda_abs_le_tau_sq T ρ zero_le_one hρ_bd hr1
        rw [one_pow, one_mul] at hlam
        rw [abs_mul]
        refine mul_le_mul hlam ?_ (abs_nonneg _) (sq_nonneg _)
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ ((Y : ℝ) * Real.log (X : ℝ) * ((exceptional X).card : ℝ))
          fun a₀ ha₀ => ?_).trans ?_
        · have ha₀1 := (mem_Icc.mp ha₀).1
          have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          rw [abs_mul]
          refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ) * ((exceptional X).card : ℝ))
            fun d₀ hd₀ => ?_).trans ?_
          · obtain ⟨hd₀2, hd₀Y⟩ := mem_Icc.mp hd₀
            have hL1 : 1 ≤ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
              Nat.lcm_pos (by omega) (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
            have hlat := copLatticeCount_approx hx1 hd1 hL1 hcd hYt
            have hlat' : |(copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y t : ℝ) -
                dens * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
                ((exceptional X).card : ℝ) := by
              unfold invCop; dsimp [dens]
              simpa only [mul_ite, mul_zero, div_eq_mul_inv] using hlat
            rw [abs_mul]
            exact mul_le_mul (BadModulus.weight_bound (by omega) (hd₀Y.trans hYX))
              hlat' (abs_nonneg _) hlog_pos.le
          · rw [nsmul_eq_mul, Nat.card_Icc]
            have hcardY : ((Y + 1 - 2 : ℕ) : ℝ) ≤ (Y : ℝ) := by
              exact_mod_cast (show Y + 1 - 2 ≤ Y by omega)
            calc ((Y + 1 - 2 : ℕ) : ℝ) * (Real.log (X : ℝ) * ((exceptional X).card : ℝ))
                ≤ (Y : ℝ) * (Real.log (X : ℝ) * ((exceptional X).card : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcardY (by positivity)
              _ = (Y : ℝ) * Real.log (X : ℝ) * ((exceptional X).card : ℝ) := by ring
        · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      calc (∑ r ∈ Icc 1 (T * T), _)
          ≤ ∑ r ∈ Icc 1 (T * T),
              (tau r) ^ 2 * ((Z₀ : ℝ) * ((Y : ℝ) * Real.log (X : ℝ) * ((exceptional X).card : ℝ))) :=
            sum_le_sum hper_r
        _ = (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) *
              ((Z₀ : ℝ) * ((Y : ℝ) * Real.log (X : ℝ) * ((exceptional X).card : ℝ))) :=
            (sum_mul _ _ _).symm
        _ ≤ (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) *
              ((Z₀ : ℝ) * ((Y : ℝ) * Real.log (X : ℝ) * ((exceptional X).card : ℝ))) :=
            mul_le_mul_of_nonneg_right hr_tau2 (by positivity)
        _ = 16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
            push_cast; ring
    have hmain_low_bd : |Main_low + ((t - Y : ℕ) : ℝ) * localFactor X d| ≤
        ((X : ℝ) / (d : ℝ)) * (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) := by
      let P_box := Icc 1 (T * T) ×ˢ Icc 1 Z₀
      have hbox_eq : Main_low =
          -dens * (∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop (d * X) d₀) -
          dens * ∑ p ∈ P_box.erase (1, 1),
            selbergLambda T ρ p.1 * (moebius p.2 : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ *
                invCop (d * X) (Nat.lcm d₀ (Nat.lcm p.1 (p.2 ^ 2))) := by
        dsimp only [Main_low]
        have h11_mem : (1, 1) ∈ P_box :=
          mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.mul_pos hT1 hT1⟩, mem_Icc.mpr ⟨le_rfl, hZ1⟩⟩
        have hprod : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
            ∑ p ∈ P_box, selbergLambda T ρ p.1 * (moebius p.2 : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop (d * X) (Nat.lcm d₀ (Nat.lcm p.1 (p.2 ^ 2))) := by
          dsimp only [P_box]
          rw [sum_product]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun a₀ _ => by ring
        have hterm11 : selbergLambda T ρ (1, 1).1 * (moebius (1, 1).2 : ℝ) *
            (∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop (d * X) (Nat.lcm d₀ (Nat.lcm (1, 1).1 ((1, 1).2 ^ 2)))) =
            ∑ d₀ ∈ Icc 2 Y, weight d₀ * invCop (d * X) d₀ := by
          dsimp only
          rw [selbergLambda_one hT1 ρ hρ1, moebius_apply_one, Int.cast_one, one_mul, one_mul]
          exact sum_congr rfl fun d₀ _ => by simp
        rw [hprod, ← add_sum_erase _ _ h11_mem, hterm11]; ring
      rw [hbox_eq, invCop_low_r1]
      have hloc_id : ((t - Y : ℕ) : ℝ) * localFactor X d =
          dens * (((d * X : ℕ) : ℝ) / ((d * X).totient : ℝ)) := by
        dsimp [dens]; unfold localFactor
        rw [if_pos hcd, Nat.totient_mul hcd]
        have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hX_ne : (X : ℝ) ≠ 0 := hXp.ne'
        have hdt_ne : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
        have hXt_ne : (X.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hx1).ne'
        push_cast; field_simp [hd_ne, hX_ne, hdt_ne, hXt_ne]; ring
      rw [hloc_id]
      have hcomb : (-dens * logInv (d * X) Y -
          dens * ∑ p ∈ P_box.erase (1, 1),
            selbergLambda T ρ p.1 * (moebius p.2 : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ *
                invCop (d * X) (Nat.lcm d₀ (Nat.lcm p.1 (p.2 ^ 2)))) +
          dens * (((d * X : ℕ) : ℝ) / ((d * X).totient : ℝ)) =
          -dens * (logInv (d * X) Y - ((d * X : ℕ) : ℝ) / ((d * X).totient : ℝ)) -
          dens * ∑ p ∈ P_box.erase (1, 1),
            selbergLambda T ρ p.1 * (moebius p.2 : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ *
                invCop (d * X) (Nat.lcm d₀ (Nat.lcm p.1 (p.2 ^ 2))) := by ring
      rw [hcomb]
      have hgt1_sum : |∑ p ∈ P_box.erase (1, 1),
          selbergLambda T ρ p.1 * (moebius p.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 Y, weight d₀ *
              invCop (d * X) (Nat.lcm d₀ (Nat.lcm p.1 (p.2 ^ 2)))| ≤
          3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hper_p : ∀ p ∈ P_box.erase (1, 1),
            |selbergLambda T ρ p.1 * (moebius p.2 : ℝ) *
              ∑ d₀ ∈ Icc 2 Y, weight d₀ *
                invCop (d * X) (Nat.lcm d₀ (Nat.lcm p.1 (p.2 ^ 2)))| ≤
            (3 * ε_plain * Real.log (X : ℝ)) *
              (((tau p.1) ^ 3 * (p.1 : ℝ)⁻¹) * (tau p.2 * (p.2 : ℝ)⁻¹)) := by
          intro p hp
          obtain ⟨hne11, hp_mem⟩ := mem_erase.mp hp
          obtain ⟨hr, ha₀⟩ := mem_product.mp hp_mem
          obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
          obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
          have hrhs_nn : 0 ≤ (3 * ε_plain * Real.log (X : ℝ)) *
              (((tau p.1) ^ 3 * (p.1 : ℝ)⁻¹) * (tau p.2 * (p.2 : ℝ)⁻¹)) :=
            mul_nonneg (by positivity)
              (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))
                (mul_nonneg (tau_nonneg _) (by positivity)))
          by_cases hsfr : Squarefree p.1
          · by_cases hsfa : Squarefree p.2
            · let R := Nat.lcm p.1 p.2
              have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
              have hR2 : 2 ≤ R := by
                by_contra hlt2
                have hR_eq1 : R = 1 := by omega
                have hp1 : p.1 = 1 := Nat.eq_one_of_dvd_one (hR_eq1 ▸ Nat.dvd_lcm_left p.1 p.2)
                have hp2 : p.2 = 1 := Nat.eq_one_of_dvd_one (hR_eq1 ▸ Nat.dvd_lcm_right p.1 p.2)
                exact hne11 (Prod.ext hp1 hp2)
              have hR_le : R ≤ T * T * Z₀ :=
                (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
              have hRX : R ≤ X := hR_le.trans hTTZ_X
              have hYR : 1 ≤ Y / R := hYTZ.trans (Nat.div_le_div_left hR_le hR1)
              have hann := invCop_low_gt1_annihilation (M := d * X) hsfr hsfa hR2 hRX hYX hYR
                (hplain_Y R (mem_Icc.mpr ⟨hR2, hR_le⟩))
              have hlam := selbergLambda_abs_le_tau_sq T ρ zero_le_one hρ_bd hr1
              rw [one_pow, one_mul] at hlam
              have hmu : |(moebius p.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have htauR : tau R ≤ tau p.1 * tau p.2 := by
                have hdiv_sub : R.divisors ⊆ (p.1 * p.2).divisors := fun u hu => by
                  rw [Nat.mem_divisors] at hu ⊢
                  exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul p.1 p.2), (Nat.mul_pos hr1 ha₀1).ne'⟩
                exact (show tau R ≤ tau (p.1 * p.2) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                  (VaughanDivisors.submul p.1 p.2)
              have hr_le_R : (p.1 : ℝ) ≤ (R : ℝ) := by
                exact_mod_cast Nat.le_of_dvd hR1 (Nat.dvd_lcm_left p.1 p.2)
              have hinvR : ((R : ℝ) * (p.2 : ℝ))⁻¹ ≤ ((p.1 : ℝ) * (p.2 : ℝ))⁻¹ :=
                inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hr_le_R (Nat.cast_nonneg p.2))
              rw [abs_mul, abs_mul]
              calc |selbergLambda T ρ p.1| * |(moebius p.2 : ℝ)| * _
                  ≤ (tau p.1) ^ 2 * 1 *
                      (3 * ε_plain * Real.log (X : ℝ) * (tau p.1 * tau p.2) *
                        ((p.1 : ℝ) * (p.2 : ℝ))⁻¹) := by
                    refine mul_le_mul (mul_le_mul hlam hmu (abs_nonneg _) (sq_nonneg _)) ?_
                      (abs_nonneg _) (by positivity)
                    rw [div_eq_mul_inv] at hann
                    exact hann.trans (mul_le_mul
                      (mul_le_mul_of_nonneg_left htauR (by positivity)) hinvR
                      (by positivity) (mul_nonneg (by positivity) (mul_nonneg (tau_nonneg _) (tau_nonneg _))))
                _ = (3 * ε_plain * Real.log (X : ℝ)) *
                      (((tau p.1) ^ 3 * (p.1 : ℝ)⁻¹) * (tau p.2 * (p.2 : ℝ)⁻¹)) := by
                    rw [mul_inv]; ring
            · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, mul_zero, zero_mul, abs_zero]
              exact hrhs_nn
          · rw [selbergLambda_zero_of_not_squarefree T ρ hρ_sf hsfr, zero_mul, zero_mul, abs_zero]
            exact hrhs_nn
        calc (∑ p ∈ P_box.erase (1, 1), _)
            ≤ ∑ p ∈ P_box.erase (1, 1),
                (3 * ε_plain * Real.log (X : ℝ)) *
                  (((tau p.1) ^ 3 * (p.1 : ℝ)⁻¹) * (tau p.2 * (p.2 : ℝ)⁻¹)) :=
              sum_le_sum hper_p
          _ ≤ ∑ p ∈ P_box,
                (3 * ε_plain * Real.log (X : ℝ)) *
                  (((tau p.1) ^ 3 * (p.1 : ℝ)⁻¹) * (tau p.2 * (p.2 : ℝ)⁻¹)) :=
              sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
                (fun p _ _ => mul_nonneg (by positivity)
                  (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))
                    (mul_nonneg (tau_nonneg _) (by positivity))))
          _ = (3 * ε_plain * Real.log (X : ℝ)) *
                (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) *
                (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
              dsimp [P_box]; rw [← mul_sum, sum_product]
              simp_rw [← mul_sum]; rw [← sum_mul, ← mul_assoc]
          _ ≤ (3 * ε_plain * Real.log (X : ℝ)) *
                ((2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8) *
                ((2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr_inv3 (by positivity)) ha_inv1
                (sum_nonneg fun _ _ => mul_nonneg (tau_nonneg _) (by positivity)) (by positivity)
          _ = 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11 := by ring
      refine (abs_sub _ _).trans ?_
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hdens_nn, abs_mul, abs_of_nonneg hdens_nn]
      calc dens * |logInv (d * X) Y - ((d * X : ℕ) : ℝ) / ((d * X).totient : ℝ)| +
              dens * |∑ p ∈ P_box.erase (1, 1), _|
          ≤ ((X : ℝ) / (d : ℝ)) * ε_log +
              ((X : ℝ) / (d : ℝ)) * (3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) :=
            add_le_add (mul_le_mul hdens_le hlogInv (abs_nonneg _) (by positivity))
              (mul_le_mul hdens_le hgt1_sum (abs_nonneg _) (by positivity))
        _ = _ := by ring
    have hrew_tot : S_low + ((t - Y : ℕ) : ℝ) * localFactor X d =
        (S_low - Main_low) + (Main_low + ((t - Y : ℕ) : ℝ) * localFactor X d) := by ring
    rw [hrew_tot]
    exact (abs_add_le _ _).trans ((add_le_add hrem_low hmain_low_bd).trans_eq (by ring))
  -- 3. `S_I` via `abel_direct_log_Ioc` + `invCop_gammaUV_bound`
  have hI_approx : |S_I| ≤
      ((X : ℝ) / (d : ℝ)) * (4 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 22) +
      128 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7 := by
    let c_I (m : ℕ) : ℝ :=
      if Nat.ModEq d m X ∧ Nat.Coprime m X then
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) * W m * muTypeI U V m
      else 0
    have hSI_eq : S_I = ∑ m ∈ Ioc Y t, c_I m * Real.log (m : ℝ) := by
      dsimp [S_I, S_dom, c_I]; rw [sum_filter]
      exact sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hSI_eq]
    let E_I0 : ℝ := ((X : ℝ) / (d : ℝ)) * (2 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 21) +
      64 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 6
    have hEI0_nn : 0 ≤ E_I0 := by dsimp [E_I0]; positivity
    have hpref_I : ∀ s ∈ Icc Y t, |∑ m ∈ Ioc Y s, c_I m| ≤ E_I0 := by
      intro s hs
      obtain ⟨hYs, hst⟩ := mem_Icc.mp hs
      have hsX : s ≤ X := hst.trans htX
      have hfub_s : (∑ m ∈ Ioc Y s, c_I m) =
          -∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ *
                (copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y s : ℝ) := by
        have hdom_s : (∑ m ∈ Ioc Y s, c_I m) =
            -∑ m ∈ (Ioc Y s).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X),
              (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) * W m * (-muTypeI U V m) := by
          dsimp [c_I]; rw [sum_filter, ← sum_neg_distrib]
          exact sum_congr rfl fun m _ => by split_ifs <;> ring
        rw [hdom_s]
        congr 1
        have hpt_m : ∀ m ∈ (Ioc Y s).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X),
            (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m then (moebius a₀ : ℝ) else 0) * W m * (-muTypeI U V m) =
            ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₀ ∈ Icc 1 (U * V),
              if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m then
                selbergLambda T ρ r * ((moebius a₀ : ℝ) * gammaUV U V d₀)
              else 0 := by
          intro m hm
          have hgtY : Y < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
          have hm0 : 0 < m := by omega
          dsimp [W]; unfold muTypeI; rw [neg_neg, presieve_divisor_expansion hm0 ρ]
          have hset_r : m.divisors.filter (fun r => r ≤ T * T) =
              (Icc 1 (T * T)).filter (fun r => r ∣ m) := by
            ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
          have hset_d : m.divisors.filter (fun d₀ => d₀ ≤ U * V) =
              (Icc 1 (U * V)).filter (fun d₀ => d₀ ∣ m) := by
            ext d₀; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
          rw [hset_r, hset_d, sum_filter, sum_filter, mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_mul, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
          simp only [Nat.lcm_dvd_iff]
          by_cases hr : r ∣ m <;> by_cases ha : a₀ ^ 2 ∣ m <;> by_cases hd₀ : d₀ ∣ m <;>
            simp [hr, ha, hd₀]
        rw [sum_congr rfl hpt_m, sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
        rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
        unfold copLatticeCount
        have hcard_eq : (((Ioc Y s).filter
            (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m)).card : ℝ) =
            ∑ m ∈ (Ioc Y s).filter (fun m => Nat.ModEq d m X ∧ Nat.Coprime m X),
              if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m then (1 : ℝ) else 0 := by
          rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext m; simp only [mem_filter]; tauto
        rw [hcard_eq, mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hfub_s, abs_neg]
      let dens_s : ℝ := (((s - Y : ℕ) : ℝ) / (d : ℝ)) * ((X.totient : ℝ) / (X : ℝ))
      have hdens_s_nn : 0 ≤ dens_s := by dsimp [dens_s]; positivity
      have hdens_s_le : dens_s ≤ (X : ℝ) / (d : ℝ) := by
        dsimp [dens_s]
        have h1 : ((s - Y : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.sub_le s Y).trans hsX
        have h2 : (X.totient : ℝ) / (X : ℝ) ≤ 1 :=
          (div_le_one hXp).mpr (by exact_mod_cast Nat.totient_le X)
        calc (((s - Y : ℕ) : ℝ) / (d : ℝ)) * ((X.totient : ℝ) / (X : ℝ))
            ≤ ((X : ℝ) / (d : ℝ)) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right h1 hd_pos.le) h2 (by positivity) (by positivity)
          _ = (X : ℝ) / (d : ℝ) := mul_one _
      let Main_s : ℝ := dens_s * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))
      have hsp_s : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ *
              (copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y s : ℝ)) =
          Main_s + ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ *
                ((copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y s : ℝ) -
                  dens_s * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) := by
        dsimp [Main_s]; simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₀ _ => by ring
      rw [hsp_s]
      have hmain_s_bd : |Main_s| ≤
          ((X : ℝ) / (d : ℝ)) * (2 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 21) := by
        dsimp [Main_s]; rw [abs_mul, abs_of_nonneg hdens_s_nn]
        refine mul_le_mul hdens_s_le ?_ (abs_nonneg _) (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hper_r : ∀ r ∈ Icc 1 (T * T),
            |selbergLambda T ρ r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ *
                invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
            (2 * ε_plain * Real.log (X : ℝ)) *
              ((tau r) ^ 4 * (r : ℝ)⁻¹) * ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹ := by
          intro r hr
          obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
          rw [mul_sum, mul_assoc]
          refine ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum (g := fun a₀ => (2 * ε_plain * Real.log (X : ℝ)) *
              (((tau r) ^ 4 * (r : ℝ)⁻¹) * ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹))) fun a₀ ha₀ => ?_)).trans_eq ?_
          · obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
            have hrhs_ra : 0 ≤ (2 * ε_plain * Real.log (X : ℝ)) *
                (((tau r) ^ 4 * (r : ℝ)⁻¹) * ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹)) :=
              mul_nonneg (by positivity)
                (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg r) 4) (by positivity))
                  (mul_nonneg (pow_nonneg (tau_nonneg a₀) 2) (by positivity)))
            by_cases hsfr : Squarefree r
            · by_cases hsfa : Squarefree a₀
              · let R := Nat.lcm r a₀
                have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
                have hR_le : R ≤ T * T * Z₀ :=
                  (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
                have hgam := invCop_gammaUV_bound (M := d * X) hl hUX hVX hr1 ha₀1 hsfr hsfa hε_plain
                  (Or.inl (hplain_V R (mem_Icc.mpr ⟨hR1, hR_le⟩)))
                have hlam := selbergLambda_abs_le_tau_sq T ρ zero_le_one hρ_bd hr1
                rw [one_pow, one_mul] at hlam
                have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                have htauR2 : (tau R) ^ 2 ≤ (tau r) ^ 2 * (tau a₀) ^ 2 := by
                  rw [← mul_pow]
                  have hdiv_sub : R.divisors ⊆ (r * a₀).divisors := fun u hu => by
                    rw [Nat.mem_divisors] at hu ⊢
                    exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul r a₀), (Nat.mul_pos hr1 ha₀1).ne'⟩
                  exact pow_le_pow_left₀ (tau_nonneg R)
                    ((show tau R ≤ tau (r * a₀) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                      (VaughanDivisors.submul r a₀)) 2
                rw [abs_mul, abs_mul]
                calc |selbergLambda T ρ r| * (|(moebius a₀ : ℝ)| * _)
                    ≤ (tau r) ^ 2 * (1 *
                        (2 * ε_plain * Real.log (X : ℝ) * ((tau r) ^ 2 * (tau a₀) ^ 2) /
                          ((r : ℝ) * (a₀ : ℝ)))) := by
                      refine mul_le_mul hlam (mul_le_mul hmu ?_ (abs_nonneg _) zero_le_one)
                        (by positivity) (sq_nonneg _)
                      exact hgam.trans (div_le_div_of_nonneg_right
                        (mul_le_mul_of_nonneg_left htauR2 (by positivity)) (by positivity))
                  _ = (2 * ε_plain * Real.log (X : ℝ)) *
                        (((tau r) ^ 4 * (r : ℝ)⁻¹) * ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹)) := by
                      rw [div_eq_mul_inv, mul_inv]; ring
              · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, zero_mul, mul_zero, abs_zero]
                exact hrhs_ra
            · rw [selbergLambda_zero_of_not_squarefree T ρ hρ_sf hsfr, zero_mul, abs_zero]
              exact hrhs_ra
          · rw [← mul_sum, ← mul_sum, mul_assoc]
        calc (∑ r ∈ Icc 1 (T * T), _)
            ≤ ∑ r ∈ Icc 1 (T * T),
                (2 * ε_plain * Real.log (X : ℝ)) *
                  ((tau r) ^ 4 * (r : ℝ)⁻¹) * ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹ :=
              sum_le_sum hper_r
          _ = (2 * ε_plain * Real.log (X : ℝ)) *
                (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r : ℝ)⁻¹) *
                (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by
              rw [← sum_mul, ← mul_sum]
          _ ≤ (2 * ε_plain * Real.log (X : ℝ)) *
                ((2 : ℝ) ^ 16 * (Real.log (X : ℝ)) ^ 16) *
                ((2 : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hr_inv4 (by positivity)) ha_inv2
                (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
          _ = 2 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 21 := by ring
      have hrem_s_bd : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ *
              ((copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y s : ℝ) -
                dens_s * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))))| ≤
          64 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
        have hd_tau1 : (∑ d₀ ∈ Icc 1 (U * V), tau d₀) ≤
            4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hHUV : H (U * V) ≤ 2 * Real.log (X : ℝ) :=
            (hmono (hUV_Y.trans hYX)).trans hHX
          calc (∑ d₀ ∈ Icc 1 (U * V), tau d₀)
              ≤ ((U * V : ℕ) : ℝ) * (H (U * V)) ^ 2 := by simpa using tau_pow_sum 1 (U * V)
            _ ≤ (Y : ℝ) * (2 * Real.log (X : ℝ)) ^ 2 :=
                mul_le_mul (by exact_mod_cast hUV_Y) (pow_le_pow_left₀ (hpos _) hHUV 2)
                  (pow_nonneg (hpos _) 2) (Nat.cast_nonneg Y)
            _ = 4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hper_r2 : ∀ r ∈ Icc 1 (T * T),
            |selbergLambda T ρ r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V), gammaUV U V d₀ *
                ((copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y s : ℝ) -
                  dens_s * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))))| ≤
            (tau r) ^ 2 * ((Z₀ : ℝ) * ((4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) *
              ((exceptional X).card : ℝ))) := by
          intro r hr
          have hr1 := (mem_Icc.mp hr).1
          have hlam := selbergLambda_abs_le_tau_sq T ρ zero_le_one hρ_bd hr1
          rw [one_pow, one_mul] at hlam
          rw [abs_mul]
          refine mul_le_mul hlam ?_ (abs_nonneg _) (sq_nonneg _)
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _
            ((4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) * ((exceptional X).card : ℝ))
            fun a₀ ha₀ => ?_).trans ?_
          · have ha₀1 := (mem_Icc.mp ha₀).1
            have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            rw [abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
            refine (abs_sum_le_sum_abs _ _).trans ?_
            calc (∑ d₀ ∈ Icc 1 (U * V), |gammaUV U V d₀ * _|)
                ≤ ∑ d₀ ∈ Icc 1 (U * V), tau d₀ * ((exceptional X).card : ℝ) := by
                  refine sum_le_sum fun d₀ hd₀ => ?_
                  have hd₀1 := (mem_Icc.mp hd₀).1
                  have hL1 : 1 ≤ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
                    Nat.lcm_pos hd₀1 (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
                  have hlat := copLatticeCount_approx hx1 hd1 hL1 hcd hYs
                  have hlat' : |(copLatticeCount X d (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y s : ℝ) -
                      dens_s * invCop (d * X) (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
                      ((exceptional X).card : ℝ) := by
                    unfold invCop; dsimp [dens_s]
                    simpa only [mul_ite, mul_zero, div_eq_mul_inv] using hlat
                  rw [abs_mul]
                  exact mul_le_mul (gammaUV_abs_le_tau U V d₀) hlat' (abs_nonneg _) (tau_nonneg d₀)
              _ = (∑ d₀ ∈ Icc 1 (U * V), tau d₀) * ((exceptional X).card : ℝ) := (sum_mul _ _ _).symm
              _ ≤ (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) * ((exceptional X).card : ℝ) :=
                  mul_le_mul_of_nonneg_right hd_tau1 (Nat.cast_nonneg _)
          · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        calc (∑ r ∈ Icc 1 (T * T), _)
            ≤ ∑ r ∈ Icc 1 (T * T),
                (tau r) ^ 2 * ((Z₀ : ℝ) * ((4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) *
                  ((exceptional X).card : ℝ))) := sum_le_sum hper_r2
          _ = (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) *
                ((Z₀ : ℝ) * ((4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) * ((exceptional X).card : ℝ))) :=
              (sum_mul _ _ _).symm
          _ ≤ (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) *
                ((Z₀ : ℝ) * ((4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2) * ((exceptional X).card : ℝ))) :=
              mul_le_mul_of_nonneg_right hr_tau2 (by positivity)
          _ = 64 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) *
                (Real.log (X : ℝ)) ^ 6 := by
              push_cast; ring
      exact (abs_add_le _ _).trans (add_le_add hmain_s_bd hrem_s_bd)
    exact (abel_direct_log_Ioc hY1 hYt htX c_I hEI0_nn hpref_I).trans_eq (by dsimp [E_I0]; ring)
  -- 4. Combine `S_lam + S_low + S_I` (canceling `((t - Y) : ℝ) * localFactor X d`)
  have hcancel_lam_low : S_lam + S_low + S_I =
      (S_lam - ((t - Y : ℕ) : ℝ) * localFactor X d) +
      (S_low + ((t - Y : ℕ) : ℝ) * localFactor X d) + S_I := by ring
  rw [hcancel_lam_low]
  have h11_22 : (Real.log (X : ℝ)) ^ 11 ≤ (Real.log (X : ℝ)) ^ 22 :=
    pow_le_pow_right₀ hl (by omega)
  have h5_7 : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 7 :=
    pow_le_pow_right₀ hl (by omega)
  have hpre1 : 0 ≤ ((X : ℝ) / (d : ℝ)) * (3 * (2 : ℝ) ^ 10 * ε_plain) := by positivity
  have hpre2 : 0 ≤ 16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) := by positivity
  have h10_20 : (3 : ℝ) * (2 : ℝ) ^ 10 ≤ 4 * (2 : ℝ) ^ 20 := by norm_num
  have hlow_up : ((X : ℝ) / (d : ℝ)) *
        (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) +
      16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 5 ≤
      ((X : ℝ) / (d : ℝ)) *
        (ε_log + 4 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 22) +
      16 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional X).card : ℝ) * (Real.log (X : ℝ)) ^ 7 := by
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ ε_log) (by positivity)
      calc 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11
          ≤ 4 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 11 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10_20 hε_plain) (by positivity)
        _ ≤ 4 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 22 :=
            mul_le_mul_of_nonneg_left h11_22 (by positivity)
    · exact mul_le_mul_of_nonneg_left h5_7 hpre2
  have htri3 := (abs_add_le
    ((S_lam - ((t - Y : ℕ) : ℝ) * localFactor X d) + (S_low + ((t - Y : ℕ) : ℝ) * localFactor X d))
    S_I).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [htri3, hlam_approx, hlow_approx.trans hlow_up, hI_approx]



end
end GoldbachZfcReduction.Paper7BilateralUnconditional
