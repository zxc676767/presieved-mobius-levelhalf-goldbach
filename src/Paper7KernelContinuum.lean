import Paper7FullSiegelWalfisz
import Paper7BilateralComposite
import Paper7SieveLaw
import GoldbachZfcReduction.UniversalZeroCone
import GoldbachZfcReduction.EtaThreeTwentiethsAnd108Cert
import GoldbachZfcReduction.SuperZeroConeFareyBilinearAnd10823Cert
import GoldbachZfcReduction.TopShellFareyGapDichotomyAndBoundaryCalculus
import GoldbachZfcReduction.BarnesGaussJacobi3DSimplexAndEta532Cert
import GoldbachZfcReduction.AntiParityAndRoughKernelLaws
import GoldbachZfcReduction.ContinuumSimplexBridgeSubsetPeelingAndWeightedSubblock
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds

/- Paper 7, Theorem 1.4 (`thm:presieved`), Part A:
   1. Exact equivalence `K_UVY U V Y m = GoldbachZfcReduction.K_UV U V Y m` (`1 ≤ m`),
      transferring all structural zero-cone, super-zero-cone, `U`-rough splitting,
      triprime dichotomy, SOS rank-barrier, and CRT dual-phase laws onto `K_UVY`.
   2. Exact Mathlib `intervalIntegral` closed-form evaluations of all Theorem 1.4
      continuum mass integrals (`64*(log(8/7) - 17/128) + log(7/2)`,
      `log((2 - δ)*(1 + 3δ)/((1 - 3δ)*(1 + 2δ)))`, `θ_U^(2n)/(2n)`,
      `M_2^-(0^+, 0^+) = log 2`, `M_3^+(0^+, 0^+) = π^2 / 12`, `1 < π^2 * log 2 / 6`).
   3. Unconditional ZFC coprime inverse-Moebius & log-inverse asymptotics
      (`plainInv_uniform_any_eta`, `logInv_uniform_any_eta`) across all `0 < m ≤ X^4`
      and exact radical totient-LCM identity (`radical_lcm_mobius_sum`). -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace GoldbachZfcReduction.Paper7KernelContinuum
noncomputable section
open Finset Filter Real ArithmeticFunction
open Paper7Cut WeightedPan LevelHalf BadModulus ProgressionBridge
open UniformTransfer SquareScales SquareCoordinates SquareMain LogMoment
open KernelSupport KernelMass KernelTransfer ExceptionalCount OrdinaryRange
open VaughanIdentity VaughanDivisors DivisorTail Paper7Series
open OddProgressions Paper7VaughanMu Paper7PartICop PresievedFormula Paper7Square
open Paper7PresievedKernel Paper7BilateralComposite Paper7FullSiegelWalfisz
open scoped ArithmeticFunction Classical Topology

/- ### 1. Exact Equivalence `K_UVY = K_UV` and Pointwise Structural Transfers -/

theorem muTypeII_eq_muIIUV {U V m : ℕ} (hm : 1 ≤ m) :
    muTypeII U V m = (GoldbachZfcReduction.muIIUV U V m : ℝ) := by
  unfold muTypeII GoldbachZfcReduction.muIIUV
  change (∑ z ∈ m.divisorsAntidiagonal,
    VaughanIdentity.high U (μ : AF) z.1 * longMu V z.2) = _
  rw [Nat.sum_divisorsAntidiagonal (fun u w => VaughanIdentity.high U (μ : AF) u * longMu V w),
    Int.cast_sum, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  have _ := hm
  have _ := hu
  rw [VaughanIdentity.high_apply]
  by_cases hUu : U < u
  · rw [if_pos hUu, if_pos hUu, Int.cast_sum, sum_filter, longMu, coe_mul_zeta_apply, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [VaughanIdentity.high_apply]
    by_cases hVv : V < v
    · rw [if_pos hVv, if_pos hVv, intCoe_apply, intCoe_apply, Int.cast_mul]
    · rw [if_neg hVv, if_neg hVv, mul_zero]
  · rw [if_neg hUu, if_neg hUu, zero_mul]

theorem cell_sum_eq_superYProperSum {Y m : ℕ} (hm : 1 ≤ m) :
    (∑ e ∈ Icc 2 m, Paper7Cut.cell m e Y) = GoldbachZfcReduction.superYProperSum Y m := by
  have hm0 : 0 < m := hm
  unfold GoldbachZfcReduction.superYProperSum
  have h1 : (∑ e ∈ Icc 2 m, Paper7Cut.cell m e Y) =
      ∑ e ∈ (Icc 2 m).filter (fun e => e ∣ m ∧ Y < m / e), weight (m / e) := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    unfold Paper7Cut.cell
    by_cases hd : e ∣ m
    · by_cases hy : Y < m / e <;> simp [hd, hy]
    · simp [hd]
  rw [h1]
  have h2 : -∑ d ∈ m.properDivisors.filter (fun d => Y < d),
      (moebius d : ℝ) * Real.log (d : ℝ) =
      ∑ d ∈ m.properDivisors.filter (fun d => Y < d), weight d := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold weight; ring
  rw [h2]
  refine sum_bij' (fun e _ => m / e) (fun d _ => m / d) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨heI, hdvd, hY⟩ := mem_filter.mp he
    obtain ⟨he2, _⟩ := mem_Icc.mp heI
    refine mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, ?_⟩, hY⟩
    exact Nat.div_lt_self hm0 (by omega : 1 < e)
  · intro d hd
    obtain ⟨hprop, hY⟩ := mem_filter.mp hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hprop
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
    have hdiv_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hdvd
    have hq_eq : m / (m / d) = d := Nat.div_div_self hdvd hm0.ne'
    have h2_le : 2 ≤ m / d := by
      by_contra hlt2
      have h01 : m / d = 0 ∨ m / d = 1 := by
        generalize m / d = q at hlt2 ⊢; omega
      rcases h01 with h0 | h1'
      · have : m < d := Nat.div_eq_zero_iff.mp h0 |>.resolve_left hd_pos.ne'
        omega
      · have hm_eq : d = m := by
          have := Nat.div_mul_cancel hdvd
          rw [h1', one_mul] at this; exact this
        omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2_le, Nat.div_le_self m d⟩, hdiv_dvd, by rwa [hq_eq]⟩
  · intro e he
    exact Nat.div_div_self (mem_filter.mp he).2.1 hm0.ne'
  · intro d hd
    exact Nat.div_div_self (Nat.mem_properDivisors.mp (mem_filter.mp hd).1).1 hm0.ne'
  · intro _ _; rfl

/-- Exact algebraic identity `K_UVY U V Y m = GoldbachZfcReduction.K_UV U V Y m` for all `m ≥ 1`. -/
theorem K_UVY_eq_K_UV {U V Y m : ℕ} (hm : 1 ≤ m) :
    K_UVY U V Y m = GoldbachZfcReduction.K_UV U V Y m := by
  unfold K_UVY GoldbachZfcReduction.K_UV
  rw [muTypeII_eq_muIIUV hm, cell_sum_eq_superYProperSum hm]

theorem K_UVY_universal_zero_cone {U V Y m' q : ℕ}
    (hU : 1 ≤ U) (hm'1 : 1 < m') (hnot : ¬ IsPrimePow m') (hminFac : U < m'.minFac)
    (hV : m' ≤ V) (hVY : V < Y) (hq : q.Prime) (hYq : Y < q) :
    K_UVY U V Y (m' * q) = 0 := by
  rw [K_UVY_eq_K_UV (Nat.mul_pos (by omega) hq.pos)]
  exact GoldbachZfcReduction.K_UV_universal_zero_cone_of_not_isPrimePow
    hU hm'1 hnot hminFac hV hVY hq hYq

theorem K_UVY_roughness_free_skew_dichotomy {U V Y m' q : ℕ}
    (hU : 1 ≤ U) (hm'1 : 1 < m') (hnotpp : ¬ IsPrimePow m')
    (hV : m' ≤ V) (hVY : V < Y) (hq : q.Prime) (hYq : Y < q) :
    K_UVY U V Y (m' * q) =
      if m' ≤ U then -(moebius m' : ℝ) * Real.log ((m' * q : ℕ) : ℝ) else 0 := by
  rw [K_UVY_eq_K_UV (Nat.mul_pos (by omega) hq.pos)]
  exact GoldbachZfcReduction.K_UV_roughness_free_skew_dichotomy hU hm'1 hnotpp hV hVY hq hYq

theorem K_UVY_polynomial_super_zero_cone {m' q U V Y X : ℕ}
    (hu : 1 ≤ U) (huy : U ≤ Y) (hv : m' ≤ V) (hy : V < Y)
    (hq : q.Prime) (hyq : Y < q) (hk : 2 ≤ m'.primeFactors.card)
    (hc : Nat.Coprime m' X) (L : ℝ) (P : Polynomial ℝ)
    (hd : P.natDegree < m'.primeFactors.card) :
    (Paper7SieveLaw.restricted U X (m' * q) L (fun z => P.eval z)) ^ 2 *
      K_UVY U V Y (m' * q) = 0 := by
  have hm'1 : 1 < m' := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega))
  rw [K_UVY_eq_K_UV (Nat.mul_pos (by omega) hq.pos)]
  exact Paper7SieveLaw.polynomial_law hu huy hv hy hq hyq hk hc L P hd

theorem K_UVY_power_profile_super_zero_cone {m' q U V Y X d : ℕ}
    (hu : 1 ≤ U) (huy : U ≤ Y) (hv : m' ≤ V) (hy : V < Y)
    (hq : q.Prime) (hyq : Y < q) (hd : 1 ≤ d) (hk : d < m'.primeFactors.card)
    (hc : Nat.Coprime m' X) (L : ℝ) :
    (Paper7SieveLaw.restricted U X (m' * q) L (fun z => 1 - z ^ d)) ^ 2 *
      K_UVY U V Y (m' * q) = 0 := by
  have hm'1 : 1 < m' := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega))
  rw [K_UVY_eq_K_UV (Nat.mul_pos (by omega) hq.pos)]
  exact Paper7SieveLaw.paper_law hu huy hv hy hq hyq hd hk hc L

theorem K_UVY_power_profile_super_zero_cone_sharp {m' q U V Y X : ℕ}
    (hm : Squarefree m') (ht : m' ≤ U) (huy : U ≤ Y) (hv : m' ≤ V) (hy : V < Y)
    (hq : q.Prime) (hyq : Y < q) (hk : 2 ≤ m'.primeFactors.card)
    (hc : Nat.Coprime m' X) {L : ℝ} (hl : L ≠ 0) :
    (Paper7SieveLaw.restricted U X (m' * q) L (fun z => 1 - z ^ m'.primeFactors.card)) ^ 2 *
      K_UVY U V Y (m' * q) ≠ 0 := by
  have hm'1 : 1 < m' := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega))
  rw [K_UVY_eq_K_UV (Nat.mul_pos (by omega) hq.pos)]
  exact Paper7SieveLaw.sharp hm ht huy hv hy hq hyq hk hc hl

theorem K_UVY_u_rough_split {U V Y m : ℕ}
    (hU : 1 ≤ U) (hVY : V ≤ Y) (hVm : V < m) (_hsf : Squarefree m) (hmin : U < m.minFac) :
    K_UVY U V Y m =
      Real.log (m : ℝ) *
        (∑ v ∈ m.properDivisors.filter (fun v => V < v ∧ v ≤ Y), (moebius v : ℝ)) +
      ∑ d ∈ m.properDivisors.filter (fun d => Y < d),
        (moebius d : ℝ) * Real.log (((m / d : ℕ) : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : 0 < m := hm1
  rw [K_UVY_eq_K_UV hm1]
  unfold GoldbachZfcReduction.K_UV GoldbachZfcReduction.superYProperSum
  have hmuII : (GoldbachZfcReduction.muIIUV U V m : ℝ) =
      -∑ v ∈ m.properDivisors.filter (fun v => V < v), (moebius v : ℝ) := by
    unfold GoldbachZfcReduction.muIIUV
    have hdiv_all := GoldbachZfcReduction.minFac_gt_imp_divisor_gt hm0 hmin
    have hswap :
        (∑ u ∈ m.divisors.filter (fun u => U < u),
          ∑ v ∈ (m / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v)) =
        ∑ v ∈ m.divisors.filter (fun v => V < v),
          (moebius v) * ∑ u ∈ (m / v).divisors.filter (fun u => U < u), moebius u := by
      calc (∑ u ∈ m.divisors.filter (fun u => U < u),
              ∑ v ∈ (m / u).divisors.filter (fun v => V < v), (moebius u) * (moebius v))
          = ∑ p ∈ (m.divisors ×ˢ m.divisors).filter (fun p => U < p.1 ∧ V < p.2 ∧ p.1 * p.2 ∣ m),
              (moebius p.1) * (moebius p.2) := by
            rw [(sum_sigma (m.divisors.filter (fun u => U < u))
              (fun u => (m / u).divisors.filter (fun v => V < v))
              (fun z => (moebius z.1) * (moebius z.2))).symm]
            refine sum_bij (fun z _ => (z.1, z.2)) ?_ ?_ ?_ ?_
            · intro z hz
              obtain ⟨hu, hv⟩ := mem_sigma.mp hz
              obtain ⟨hud, hUu⟩ := mem_filter.mp hu
              obtain ⟨hvd, hVv⟩ := mem_filter.mp hv
              have hudvd := (Nat.mem_divisors.mp hud).1
              have hvdvd := (Nat.mem_divisors.mp hvd).1
              have hprod : z.1 * z.2 ∣ m := by
                rw [← Nat.mul_div_cancel' hudvd]
                exact Nat.mul_dvd_mul_left z.1 hvdvd
              exact mem_filter.mpr ⟨mem_product.mpr
                ⟨hud, Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left z.2 z.1) hprod, hm0.ne'⟩⟩,
                hUu, hVv, hprod⟩
            · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              dsimp at h1 h2; subst h1; subst h2; rfl
            · rintro ⟨u, v⟩ hp
              obtain ⟨hprod_mem, hUu, hVv, hprod⟩ := mem_filter.mp hp
              obtain ⟨hud, _⟩ := mem_product.mp hprod_mem
              have hudvd := (Nat.mem_divisors.mp hud).1
              have hupos := Nat.pos_of_dvd_of_pos hudvd hm0
              have hvdvd : v ∣ m / u := by
                apply Nat.dvd_of_mul_dvd_mul_left hupos
                rwa [Nat.mul_div_cancel' hudvd]
              exact ⟨⟨u, v⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hud, hUu⟩,
                mem_filter.mpr ⟨Nat.mem_divisors.mpr
                  ⟨hvdvd, (Nat.div_pos (Nat.le_of_dvd hm0 hudvd) hupos).ne'⟩, hVv⟩⟩, rfl⟩
            · intro _ _; rfl
        _ = ∑ v ∈ m.divisors.filter (fun v => V < v),
              (moebius v) * ∑ u ∈ (m / v).divisors.filter (fun u => U < u), moebius u := by
            symm
            simp_rw [mul_sum]
            rw [(sum_sigma (m.divisors.filter (fun v => V < v))
              (fun v => (m / v).divisors.filter (fun u => U < u))
              (fun z => (moebius z.1) * (moebius z.2))).symm]
            refine sum_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_ ?_
            · intro z hz
              obtain ⟨hv, hu⟩ := mem_sigma.mp hz
              obtain ⟨hvd, hVv⟩ := mem_filter.mp hv
              obtain ⟨hud, hUu⟩ := mem_filter.mp hu
              have hvdvd := (Nat.mem_divisors.mp hvd).1
              have hudvd := (Nat.mem_divisors.mp hud).1
              have hprod : z.2 * z.1 ∣ m := by
                rw [mul_comm, ← Nat.mul_div_cancel' hvdvd]
                exact Nat.mul_dvd_mul_left z.1 hudvd
              exact mem_filter.mpr ⟨mem_product.mpr
                ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right z.2 z.1) hprod, hm0.ne'⟩, hvd⟩,
                hUu, hVv, hprod⟩
            · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              subst h1; subst h2; rfl
            · rintro ⟨u, v⟩ hp
              obtain ⟨hprod_mem, hUu, hVv, hprod⟩ := mem_filter.mp hp
              obtain ⟨_, hvd⟩ := mem_product.mp hprod_mem
              have hvdvd := (Nat.mem_divisors.mp hvd).1
              have hvpos := Nat.pos_of_dvd_of_pos hvdvd hm0
              have hudvd : u ∣ m / v := by
                apply Nat.dvd_of_mul_dvd_mul_left hvpos
                rw [Nat.mul_div_cancel' hvdvd, mul_comm]
                exact hprod
              exact ⟨⟨v, u⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hvd, hVv⟩,
                mem_filter.mpr ⟨Nat.mem_divisors.mpr
                  ⟨hudvd, (Nat.div_pos (Nat.le_of_dvd hm0 hvdvd) hvpos).ne'⟩, hUu⟩⟩, rfl⟩
            · intro _ _; exact mul_comm _ _
    rw [hswap, Int.cast_sum]
    have hinner : ∀ v ∈ m.divisors.filter (fun v => V < v),
        ((moebius v * ∑ u ∈ (m / v).divisors.filter (fun u => U < u), moebius u : ℤ) : ℝ) =
          if v < m then -(moebius v : ℝ) else 0 := by
      intro v hv
      obtain ⟨hvd, _⟩ := mem_filter.mp hv
      have hvdvd := (Nat.mem_divisors.mp hvd).1
      have hv_le : v ≤ m := Nat.le_of_dvd hm0 hvdvd
      have hvpos : 0 < v := Nat.pos_of_dvd_of_pos hvdvd hm0
      by_cases hlt : v < m
      · rw [if_pos hlt]
        have hmv_pos : 0 < m / v := Nat.div_pos hv_le hvpos
        have hq_gt1 : 1 < m / v := by
          by_contra hle1
          have hq1 : m / v = 1 := le_antisymm (not_lt.mp hle1) hmv_pos
          have := Nat.div_mul_cancel hvdvd
          rw [hq1, one_mul] at this; omega
        have hfilt : (m / v).divisors.filter (fun u => U < u) = (m / v).divisors.erase 1 := by
          ext u; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hu, hUu⟩
            refine ⟨?_, hu⟩
            intro hu1; subst hu1; omega
          · rintro ⟨hne1, hu⟩
            refine ⟨hu, hdiv_all u (Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hu).1
              (Nat.div_dvd_of_dvd hvdvd), hm0.ne'⟩) hne1⟩
        rw [hfilt]
        have h1_mem : (1 : ℕ) ∈ (m / v).divisors := Nat.one_mem_divisors.mpr hmv_pos.ne'
        have hsum_all := GoldbachZfcReduction.sum_moebius_divisors (m / v)
        rw [if_neg hq_gt1.ne', ← Finset.add_sum_erase _ _ h1_mem,
          moebius_apply_one] at hsum_all
        have her : (∑ u ∈ (m / v).divisors.erase 1, moebius u) = -1 := by omega
        rw [her]; push_cast; ring
      · have heq_m : v = m := by omega
        subst heq_m
        rw [if_neg (lt_irrefl v), Nat.div_self hm0]
        have hem : (1 : ℕ).divisors.filter (fun u => U < u) = ∅ := by
          ext u; simp; omega
        rw [hem, sum_empty, mul_zero, Int.cast_zero]
    rw [sum_congr rfl hinner]
    have hprop_eq : m.properDivisors.filter (fun v => V < v) =
        (m.divisors.filter (fun v => V < v)).filter (fun v => v < m) := by
      ext v; simp only [mem_filter, Nat.mem_properDivisors, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hd, hlt⟩, hVv⟩ => ⟨⟨⟨hd, hm0.ne'⟩, hVv⟩, hlt⟩,
             fun ⟨⟨⟨hd, _⟩, hVv⟩, hlt⟩ => ⟨⟨hd, hlt⟩, hVv⟩⟩
    rw [hprop_eq, ← sum_neg_distrib,
      ← sum_filter (p := fun v => v < m) (f := fun v => -(moebius v : ℝ))]
  rw [hmuII]
  have hpart : m.properDivisors.filter (fun v => V < v) =
      (m.properDivisors.filter (fun v => V < v ∧ v ≤ Y)) ∪
      (m.properDivisors.filter (fun d => Y < d)) := by
    ext d; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hp, hVd⟩
      by_cases hle : d ≤ Y
      · exact Or.inl ⟨hp, hVd, hle⟩
      · exact Or.inr ⟨hp, not_le.mp hle⟩
    · rintro (⟨hp, hVd, _⟩ | ⟨hp, hYd⟩)
      · exact ⟨hp, hVd⟩
      · exact ⟨hp, lt_of_le_of_lt hVY hYd⟩
  have hdisj : Disjoint (m.properDivisors.filter (fun v => V < v ∧ v ≤ Y))
      (m.properDivisors.filter (fun d => Y < d)) := by
    rw [disjoint_left]
    intro d h1 h2
    have := (mem_filter.mp h1).2.2
    have := (mem_filter.mp h2).2
    omega
  rw [hpart, sum_union hdisj]
  have hlog_sub : ∀ d ∈ m.properDivisors.filter (fun d => Y < d),
      Real.log (m : ℝ) - Real.log (d : ℝ) = Real.log (((m / d : ℕ) : ℝ)) := by
    intro d hd
    have hdvd := (Nat.mem_properDivisors.mp (mem_filter.mp hd).1).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
    have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) hd_pos
    have hmul : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [← hmul, Real.log_mul (by positivity) (by positivity)]
    ring
  have hid := GoldbachZfcReduction.u_rough_kernel_split_identity
    (m.properDivisors.filter (fun d => Y < d))
    (fun d => (moebius d : ℝ)) (fun d => Real.log (d : ℝ))
    (Real.log (m : ℝ))
    (∑ v ∈ m.properDivisors.filter (fun v => V < v ∧ v ≤ Y), (moebius v : ℝ))
    (-(∑ v ∈ m.properDivisors.filter (fun v => V < v ∧ v ≤ Y), (moebius v : ℝ)) -
      ∑ d ∈ m.properDivisors.filter (fun d => Y < d), (moebius d : ℝ))
    (by ring)
  have hcongr := sum_congr rfl fun d hd =>
    congrArg (fun z => (moebius d : ℝ) * z) (hlog_sub d hd)
  dsimp only [] at hcongr
  linarith

theorem K_UVY_rough_triprime_dichotomy {U V Y q₁ q₂ q₃ : ℕ}
    (hU : 1 ≤ U) (hVY : V < Y)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (hUq₁ : U < q₁) (h12 : q₁ < q₂) (hq₂V : q₂ ≤ V) (h12Y : q₁ * q₂ ≤ Y) (hYq₃ : Y < q₃) :
    K_UVY U V Y (q₁ * q₂ * q₃) =
      if q₁ * q₂ ≤ V then 0 else Real.log ((q₁ * q₂ * q₃ : ℕ) : ℝ) := by
  rw [K_UVY_eq_K_UV (Nat.mul_pos (Nat.mul_pos hq₁.pos hq₂.pos) hq₃.pos)]
  exact GoldbachZfcReduction.K_UV_rough_triprime_dichotomy
    hU hVY hq₁ hq₂ hq₃ hUq₁ h12 hq₂V h12Y hYq₃

theorem K_UVY_two_super_Y_triprime_neg {U V Y q₁ q₂ q₃ : ℕ}
    (hU : 1 ≤ U) (hVY : V ≤ Y)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (hUq₁ : U < q₁) (hq₁V : q₁ ≤ V) (hYq₂ : Y < q₂) (h23 : q₂ < q₃) :
    K_UVY U V Y (q₁ * q₂ * q₃) = -Real.log (q₁ : ℝ) ∧
    K_UVY U V Y (q₁ * q₂ * q₃) < 0 := by
  rw [K_UVY_eq_K_UV (Nat.mul_pos (Nat.mul_pos hq₁.pos hq₂.pos) hq₃.pos)]
  exact GoldbachZfcReduction.K_UV_two_super_Y_triprime_neg
    hU hVY hq₁ hq₂ hq₃ hUq₁ hq₁V hYq₂ h23

theorem presieve_sos_rank_barrier {k : ℕ} (hk : 1 ≤ k) (ρ : ℕ → ℝ) :
    (((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1) ≤
      (∑ i ∈ range k, (1 + ρ i) ^ 2) + (1 + ∑ i ∈ range k, ρ i) ^ 2) ∧
    ((∑ _i ∈ range k, (1 + (-2 / ((k : ℝ) + 1))) ^ 2) +
      (1 + ∑ _i ∈ range k, (-2 / ((k : ℝ) + 1))) ^ 2 =
      ((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let S : ℝ := ∑ i ∈ range k, ρ i
  have hcs : ((k : ℝ) + S) ^ 2 ≤ (k : ℝ) * ∑ i ∈ range k, (1 + ρ i) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1 : ℝ)) (fun i => 1 + ρ i)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    have hsum : (∑ i ∈ range k, (1 + ρ i)) = (k : ℝ) + S := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rwa [hsum] at h1
  have hquad : ((k : ℝ) + S) ^ 2 + (k : ℝ) * (1 + S) ^ 2 =
      ((k : ℝ) + 1) * (S + 2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 +
        (k : ℝ) * (((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1)) := by
    field_simp [hk1_pos.ne']; ring
  refine ⟨?_, ?_⟩
  · have hmul_k : (k : ℝ) * (((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1)) ≤
        (k : ℝ) * ((∑ i ∈ range k, (1 + ρ i) ^ 2) + (1 + S) ^ 2) := by
      have hsq_nn : 0 ≤ ((k : ℝ) + 1) * (S + 2 * (k : ℝ) / ((k : ℝ) + 1)) ^ 2 := by positivity
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left hmul_k hk_pos
  · simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp [hk1_pos.ne']; ring

theorem crt_dual_phase_split {p u₂ : ℕ} (hp : 0 < p) (hu₂ : 0 < u₂)
    (h X q q_inv u1_inv k : ℤ)
    (hbez : q * q_inv = 1 + k * ((p * u₂ : ℕ) : ℤ)) :
    ((h * (q - (p : ℤ)) * X * q_inv * u1_inv : ℤ) : ℝ) / ((p * u₂ : ℕ) : ℝ) -
      (((h * X * u1_inv : ℤ) : ℝ) / ((p * u₂ : ℕ) : ℝ) -
        ((h * X * q_inv * u1_inv : ℤ) : ℝ) / (u₂ : ℝ)) =
      ((h * X * u1_inv * k : ℤ) : ℝ) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have huR : (u₂ : ℝ) ≠ 0 := by exact_mod_cast hu₂.ne'
  have hbezR : (q : ℝ) * (q_inv : ℝ) = 1 + (k : ℝ) * ((p : ℝ) * (u₂ : ℝ)) := by
    exact_mod_cast hbez
  push_cast
  have hnum : (h : ℝ) * ((q : ℝ) - (p : ℝ)) * (X : ℝ) * (q_inv : ℝ) * (u1_inv : ℝ) =
      (h : ℝ) * (X : ℝ) * (u1_inv : ℝ) * ((q : ℝ) * (q_inv : ℝ)) -
        (h : ℝ) * (p : ℝ) * (X : ℝ) * (q_inv : ℝ) * (u1_inv : ℝ) := by ring
  rw [hnum, hbezR]
  field_simp [hpR, huR]
  ring

/- ### 2. Exact Mathlib `intervalIntegral` Continuum Closed-Form Identities -/

theorem continuum_semiprime_quarter_mass_integral :
    (∫ u in (0 : ℝ)..(1 / 8 : ℝ), 64 * u ^ 2 / (1 - u)) +
      (∫ u in (1 / 8 : ℝ)..(1 / 4 : ℝ), (1 : ℝ) / (1 - u)) +
      (∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) / (u * (1 - u))) =
      64 * (Real.log (8 / 7) - 17 / 128) + Real.log (7 / 2) := by
  have h1_eq : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 8 : ℝ),
      64 * u ^ 2 / (1 - u) = (-64 * u - 64) + 64 * (1 - u)⁻¹ := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    field_simp [h1u]; ring
  have hi1a : IntervalIntegrable (fun u : ℝ => -64 * u - 64) MeasureTheory.volume 0 (1 / 8) :=
    ((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable _ _
  have hi1b : IntervalIntegrable (fun u : ℝ => 64 * (1 - u)⁻¹) MeasureTheory.volume 0 (1 / 8) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    apply continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) _)
    intro u hu; exact show (1 : ℝ) - u ≠ 0 by linarith [hu.2]
  have hev1 : (∫ u in (0 : ℝ)..(1 / 8 : ℝ), 64 * u ^ 2 / (1 - u)) =
      64 * (Real.log (8 / 7) - 17 / 128) := by
    rw [intervalIntegral.integral_congr h1_eq, intervalIntegral.integral_add hi1a hi1b]
    have hpoly : (∫ u in (0 : ℝ)..(1 / 8 : ℝ), (-64 * u - 64)) = -64 * (17 / 128 : ℝ) := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 8 : ℝ),
          HasDerivAt (fun u : ℝ => -32 * u ^ 2 - 64 * u) (-64 * x - 64) x := by
        intro x _
        have hd := (((hasDerivAt_pow 2 x).const_mul (-32 : ℝ)).sub
          ((hasDerivAt_id x).const_mul (64 : ℝ)))
        exact hd.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi1a]
      norm_num
    have hinv1 : (∫ u in (0 : ℝ)..(1 / 8 : ℝ), 64 * (1 - u)⁻¹) = 64 * Real.log (8 / 7) := by
      rw [intervalIntegral.integral_const_mul]
      have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹)
        (a := (0 : ℝ)) (b := (1 / 8 : ℝ)) (1 : ℝ)
      rw [hc, integral_inv_of_pos (by norm_num) (by norm_num)]
      congr 2; norm_num
    rw [hpoly, hinv1]; ring
  have hev2 : (∫ u in (1 / 8 : ℝ)..(1 / 4 : ℝ), (1 : ℝ) / (1 - u)) = Real.log (7 / 6) := by
    have h1d : (fun u : ℝ => (1 : ℝ) / (1 - u)) = (fun u : ℝ => (1 - u)⁻¹) :=
      funext fun _ => one_div _
    rw [h1d]
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹)
      (a := (1 / 8 : ℝ)) (b := (1 / 4 : ℝ)) (1 : ℝ)
    rw [hc, integral_inv_of_pos (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hev3 : (∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) / (u * (1 - u))) = Real.log 3 := by
    have hpf : ∀ u ∈ Set.uIcc (1 / 4 : ℝ) (1 / 2 : ℝ),
        (1 : ℝ) / (u * (1 - u)) = u⁻¹ + (1 - u)⁻¹ := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      field_simp [show u ≠ 0 by linarith [hu.1], show 1 - u ≠ 0 by linarith [hu.2]]
    have hint_a : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume (1 / 4) (1 / 2) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      exact ContinuousOn.inv₀ continuousOn_id fun u hu => by linarith [hu.1]
    have hint_b : IntervalIntegrable (fun u : ℝ => (1 - u)⁻¹) MeasureTheory.volume (1 / 4) (1 / 2) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      exact ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
        fun u hu => by linarith [hu.2]
    rw [intervalIntegral.integral_congr hpf, intervalIntegral.integral_add hint_a hint_b]
    have ha : (∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), u⁻¹) = Real.log 2 := by
      rw [integral_inv_of_pos (by norm_num) (by norm_num)]; congr 1; norm_num
    have hb : (∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 - u)⁻¹) = Real.log (3 / 2) := by
      have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹)
        (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ)) (1 : ℝ)
      rw [hc, integral_inv_of_pos (by norm_num) (by norm_num)]; congr 1; norm_num
    rw [ha, hb, ← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [hev1, hev2, hev3, add_assoc (64 * _), ← Real.log_mul (by norm_num) (by norm_num)]
  congr 2; norm_num

/-- Closed-form `P`-invariant `U`-rough negative semiprime continuum mass `M_{2, rough}^-(δ)`
    across `(δ/2, 1/2 - 3δ/2] ⊔ (1/2 - 3δ/2, 1/2 - δ] ⊔ (1/2 - δ, 1/2)` for `0 < δ < 1/5`
    (`Paper 7`, Theorem 1.4(vii), line 202 & line 366). -/
theorem continuum_rough_semiprime_neg_mass_integral {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 5) :
    (∫ u in (δ / 2)..(1 / 2 - 3 * δ / 2), u / (u * (1 - u))) +
      (∫ u in (1 / 2 - 3 * δ / 2)..(1 / 2 - δ), (1 + u) / (u * (1 - u))) +
      (∫ u in (1 / 2 - δ)..(1 / 2 : ℝ), (1 : ℝ) / (u * (1 - u))) =
      Real.log (((2 - δ) * (1 + 3 * δ)) / ((1 - 3 * δ) * (1 + 2 * δ))) := by
  have hle1 : δ / 2 ≤ 1 / 2 - 3 * δ / 2 := by linarith
  have hle2 : 1 / 2 - 3 * δ / 2 ≤ 1 / 2 - δ := by linarith
  have hle3 : 1 / 2 - δ ≤ (1 / 2 : ℝ) := by linarith
  -- Sub-band 1: `u / (u * (1 - u)) = (1 - u)⁻¹`
  have hev1 : (∫ u in (δ / 2)..(1 / 2 - 3 * δ / 2), u / (u * (1 - u))) =
      Real.log ((2 - δ) / (1 + 3 * δ)) := by
    have hpf1 : ∀ u ∈ Set.uIcc (δ / 2) (1 / 2 - 3 * δ / 2),
        u / (u * (1 - u)) = (1 - u)⁻¹ := by
      intro u hu; rw [Set.uIcc_of_le hle1] at hu
      field_simp [show u ≠ 0 by linarith [hu.1], show 1 - u ≠ 0 by linarith [hu.2]]
    rw [intervalIntegral.integral_congr hpf1]
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹)
      (a := δ / 2) (b := 1 / 2 - 3 * δ / 2) (1 : ℝ)
    rw [hc, integral_inv_of_pos (by linarith) (by linarith)]
    congr 1
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  -- Sub-band 2: `(1 + u) / (u * (1 - u)) = u⁻¹ + 2 * (1 - u)⁻¹`
  have hev2 : (∫ u in (1 / 2 - 3 * δ / 2)..(1 / 2 - δ), (1 + u) / (u * (1 - u))) =
      Real.log ((1 - 2 * δ) / (1 - 3 * δ)) + 2 * Real.log ((1 + 3 * δ) / (1 + 2 * δ)) := by
    have hpf2 : ∀ u ∈ Set.uIcc (1 / 2 - 3 * δ / 2) (1 / 2 - δ),
        (1 + u) / (u * (1 - u)) = u⁻¹ + 2 * (1 - u)⁻¹ := by
      intro u hu; rw [Set.uIcc_of_le hle2] at hu
      field_simp [show u ≠ 0 by linarith [hu.1], show 1 - u ≠ 0 by linarith [hu.2]]; ring
    have hi2a : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume
        (1 / 2 - 3 * δ / 2) (1 / 2 - δ) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hle2
      exact ContinuousOn.inv₀ continuousOn_id fun u hu => by linarith [hu.1]
    have hi2b : IntervalIntegrable (fun u : ℝ => 2 * (1 - u)⁻¹) MeasureTheory.volume
        (1 / 2 - 3 * δ / 2) (1 / 2 - δ) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hle2
      exact continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
        fun u hu => by linarith [hu.2])
    rw [intervalIntegral.integral_congr hpf2, intervalIntegral.integral_add hi2a hi2b,
      intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by linarith)]
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹)
      (a := 1 / 2 - 3 * δ / 2) (b := 1 / 2 - δ) (1 : ℝ)
    rw [hc, integral_inv_of_pos (by linarith) (by linarith)]
    have harg2a : (1 / 2 - δ) / (1 / 2 - 3 * δ / 2) = (1 - 2 * δ) / (1 - 3 * δ) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    have harg2b : (1 - (1 / 2 - 3 * δ / 2)) / (1 - (1 / 2 - δ)) = (1 + 3 * δ) / (1 + 2 * δ) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [harg2a, harg2b]
  -- Sub-band 3: `1 / (u * (1 - u)) = u⁻¹ + (1 - u)⁻¹`
  have hev3 : (∫ u in (1 / 2 - δ)..(1 / 2 : ℝ), (1 : ℝ) / (u * (1 - u))) =
      Real.log (1 / (1 - 2 * δ)) + Real.log (1 + 2 * δ) := by
    have hpf3 : ∀ u ∈ Set.uIcc (1 / 2 - δ) (1 / 2 : ℝ),
        (1 : ℝ) / (u * (1 - u)) = u⁻¹ + (1 - u)⁻¹ := by
      intro u hu; rw [Set.uIcc_of_le hle3] at hu
      field_simp [show u ≠ 0 by linarith [hu.1], show 1 - u ≠ 0 by linarith [hu.2]]
    have hi3a : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume (1 / 2 - δ) (1 / 2) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hle3
      exact ContinuousOn.inv₀ continuousOn_id fun u hu => by linarith [hu.1]
    have hi3b : IntervalIntegrable (fun u : ℝ => (1 - u)⁻¹) MeasureTheory.volume (1 / 2 - δ) (1 / 2) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hle3
      exact ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
        fun u hu => by linarith [hu.2]
    rw [intervalIntegral.integral_congr hpf3, intervalIntegral.integral_add hi3a hi3b,
      integral_inv_of_pos (by linarith) (by norm_num)]
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹)
      (a := 1 / 2 - δ) (b := (1 / 2 : ℝ)) (1 : ℝ)
    rw [hc, integral_inv_of_pos (by norm_num) (by linarith)]
    have harg3a : (1 / 2 : ℝ) / (1 / 2 - δ) = 1 / (1 - 2 * δ) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    have harg3b : (1 - (1 / 2 - δ)) / (1 - (1 / 2 : ℝ)) = 1 + 2 * δ := by ring
    rw [harg3a, harg3b]
  rw [hev1, hev2, hev3]
  have hp1 : 0 < (2 - δ) / (1 + 3 * δ) := div_pos (by linarith) (by linarith)
  have hp2 : 0 < (1 - 2 * δ) / (1 - 3 * δ) := div_pos (by linarith) (by linarith)
  have hp3 : 0 < (1 + 3 * δ) / (1 + 2 * δ) := div_pos (by linarith) (by linarith)
  have hp4 : 0 < 1 / (1 - 2 * δ) := div_pos zero_lt_one (by linarith)
  have hp5 : 0 < 1 + 2 * δ := by linarith
  have h2log : 2 * Real.log ((1 + 3 * δ) / (1 + 2 * δ)) =
      Real.log (((1 + 3 * δ) / (1 + 2 * δ)) * ((1 + 3 * δ) / (1 + 2 * δ))) := by
    rw [Real.log_mul hp3.ne' hp3.ne']; ring
  rw [h2log, ← Real.log_mul hp2.ne' (mul_pos hp3 hp3).ne',
    ← Real.log_mul hp1.ne' (mul_pos hp2 (mul_pos hp3 hp3)).ne',
    ← Real.log_mul hp4.ne' hp5.ne',
    ← Real.log_mul (mul_pos hp1 (mul_pos hp2 (mul_pos hp3 hp3))).ne' (mul_pos hp4 hp5).ne']
  congr 1
  field_simp [show (1 : ℝ) + 3 * δ ≠ 0 by linarith,
    show (1 : ℝ) - 3 * δ ≠ 0 by linarith,
    show (1 : ℝ) + 2 * δ ≠ 0 by linarith,
    show (1 : ℝ) - 2 * δ ≠ 0 by linarith]
  ring

/-- Sub-pre-sieve decoupled skew semiprime integral `I_skew(P_n; θ_U) = ∫_0^θ_U t^(2n - 1) dt = θ_U^(2n)/(2n)`
    and strict attenuation `< 1 / (2n)` for `0 ≤ θ_U < 1` (`Paper 7`, Theorem 1.4(vii), line 202 & line 366). -/
theorem sub_presieve_decoupled_skew_integral {n : ℕ} {θ_U : ℝ}
    (hn : 1 ≤ n) (hθ0 : 0 ≤ θ_U) (hθ1 : θ_U < 1) :
    (∫ t in (0 : ℝ)..θ_U, t ^ (2 * n - 1)) = θ_U ^ (2 * n) / (2 * (n : ℝ)) ∧
    θ_U ^ (2 * n) / (2 * (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
  have hcast : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul]; push_cast; ring
  have hpow_idx : 2 * n - 1 + 1 = 2 * n := by omega
  refine ⟨?_, ?_⟩
  · rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hpow_idx, hcast]
  · have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    refine div_lt_div_of_pos_right ?_ hn_pos
    exact pow_lt_one₀ hθ0 hθ1 (by omega : 2 * n ≠ 0)

/-- Continuum `(0^+, 0^+)` one-sided mass evaluations `M_2^-(0^+, 0^+) = log 2`,
    `M_3^+(0^+, 0^+) = ∑'_{n ≥ 1} 1 / (2 n^2) = π^2 / 12`, and strict collision inequality
    `1 < 2 * M_2^-(0^+, 0^+) * M_3^+(0^+, 0^+) = π^2 * log 2 / 6`
    (`Paper 7`, Theorem 1.4(vii), line 202 & line 366). -/
theorem continuum_zero_limit_M2_and_collision_product :
    (∫ u in (0 : ℝ)..(1 / 2 : ℝ), u / (u * (1 - u))) = Real.log 2 ∧
    HasSum (fun n : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2)) (Real.pi ^ 2 / 12) ∧
    (1 : ℝ) < 2 * Real.log 2 * (Real.pi ^ 2 / 12) := by
  have hM2 : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), u / (u * (1 - u))) = Real.log 2 := by
    -- Note `u / (u * (1 - u)) = (1 - u)⁻¹` a.e. on `(0, 1/2]`
    have hae : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc (0 : ℝ) (1 / 2 : ℝ) →
        u / (u * (1 - u)) = (1 - u)⁻¹ := by
      refine Filter.Eventually.of_forall fun u hu => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hu
      field_simp [show u ≠ 0 by linarith [hu.1], show 1 - u ≠ 0 by linarith [hu.2]]
    rw [intervalIntegral.integral_congr_ae hae]
    have hc := intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y⁻¹)
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (1 : ℝ)
    rw [hc, integral_inv_of_pos (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hM3 : HasSum (fun n : ℕ => (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2)) (Real.pi ^ 2 / 12) := by
    convert hasSum_zeta_two.mul_left (1 / 2 : ℝ) using 1
    ring
  have hlog2_lo : (56 / 81 : ℝ) ≤ Real.log 2 := by
    have hart := GoldbachZfcReduction.artanh_sum_le_real_log
      (t := (1 : ℝ) / 3) (by norm_num) (by norm_num) 2
    have harg : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
    rw [harg] at hart
    refine le_trans ?_ hart
    simp [Finset.sum_range_succ]
    norm_num
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2_lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hgt1 : (1 : ℝ) < 2 * Real.log 2 * (Real.pi ^ 2 / 12) := by
    have h1 : (1 : ℝ) < 2 * (56 / 81 : ℝ) * ((3.14 : ℝ) ^ 2 / 12) := by norm_num
    have h2 : 2 * (56 / 81 : ℝ) * ((3.14 : ℝ) ^ 2 / 12) ≤
        2 * Real.log 2 * (Real.pi ^ 2 / 12) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity)
        (mul_nonneg zero_le_two (le_trans (by norm_num) hlog2_lo))
    exact lt_of_lt_of_le h1 h2
  exact ⟨hM2, hM3, hgt1⟩

/- ### 3. Unconditional ZFC Coprime Inverse-Moebius & Log-Inverse Asymptotics (`0 < m ≤ X^4`) -/

def harm (m : ℕ) : ℝ := ∑ k ∈ Icc 1 m, (k : ℝ)⁻¹

def ordLog (u : ℕ) : ℝ := ∑ d ∈ Icc 1 u, -(moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)

def eulerSeq (m : ℕ) : ℝ := harm m - Real.log (m : ℝ)

theorem mobius_harm_exact {N : ℕ} (hN : 1 ≤ N) :
    (∑ d ∈ Icc 1 N, ((moebius d : ℝ) / (d : ℝ)) * harm (N / d)) = 1 := by
  unfold harm
  simp_rw [mul_sum]
  rw [← CoprimeKernel.exchange N (fun d k => ((moebius d : ℝ) / (d : ℝ)) * (k : ℝ)⁻¹)]
  have hinner : ∀ n ∈ Icc 1 N,
      (∑ d ∈ n.divisors, ((moebius d : ℝ) / (d : ℝ)) * (((n / d : ℕ) : ℝ)⁻¹)) =
        if n = 1 then 1 else 0 := by
    intro n _hn
    have heq : ∀ d ∈ n.divisors,
        ((moebius d : ℝ) / (d : ℝ)) * (((n / d : ℕ) : ℝ)⁻¹) =
          (n : ℝ)⁻¹ * (moebius d : ℝ) := by
      intro d hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, hmul]; ring
    rw [sum_congr rfl heq, ← mul_sum]
    have hmu := GoldbachZfcReduction.sum_moebius_divisors n
    by_cases h1 : n = 1
    · subst h1; rw [if_pos rfl] at hmu ⊢
      have : (∑ x ∈ (1 : ℕ).divisors, (moebius x : ℝ)) = 1 := by exact_mod_cast hmu
      rw [this]; norm_num
    · rw [if_neg h1] at hmu ⊢
      have : (∑ x ∈ n.divisors, (moebius x : ℝ)) = 0 := by exact_mod_cast hmu
      rw [this, mul_zero]
  rw [sum_congr rfl hinner, sum_ite_eq', if_pos (mem_Icc.mpr ⟨le_rfl, hN⟩)]

theorem log_succ_sub_bounds {j : ℕ} (hj : 1 ≤ j) :
    (((j + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ∧
    Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (j : ℝ)⁻¹ := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
    rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at h1
    have hsub : (j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = -(((j + 1 : ℕ) : ℝ)⁻¹) := by
      push_cast; field_simp [hj1_pos.ne']
    rw [hsub] at h1; linarith
  · have h2 := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne'] at h2
    have hsub : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = (j : ℝ)⁻¹ := by
      push_cast; field_simp [hj_pos.ne']
    rwa [hsub] at h2

theorem eulerSeq_bounds_and_diff {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    0 ≤ eulerSeq N ∧ eulerSeq N ≤ 1 ∧ |eulerSeq N - eulerSeq m| ≤ (m : ℝ)⁻¹ := by
  have hstep : ∀ j : ℕ, 1 ≤ j →
      -((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) ≤ eulerSeq (j + 1) - eulerSeq j ∧
      eulerSeq (j + 1) - eulerSeq j ≤ 0 := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := log_succ_sub_bounds hj
    have heq : eulerSeq (j + 1) - eulerSeq j =
        (((j + 1 : ℕ) : ℝ)⁻¹) - (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
      unfold eulerSeq harm
      rw [sum_Icc_succ_top (Nat.succ_pos j)]; ring
    rw [heq]
    exact ⟨by linarith, by linarith⟩
  have hdiff : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      -((a : ℝ)⁻¹ - (b : ℝ)⁻¹) ≤ eulerSeq b - eulerSeq a ∧ eulerSeq b - eulerSeq a ≤ 0 := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨hs1, hs2⟩ := hstep k (ha.trans hk)
      exact ⟨by linarith, by linarith⟩
  have h1 : eulerSeq 1 = 1 := by unfold eulerSeq harm; simp
  have hN1 : 1 ≤ N := hm.trans hmN
  obtain ⟨_, hle1⟩ := hdiff 1 N le_rfl hN1
  have hN_le1 : eulerSeq N ≤ 1 := by linarith
  have hN_nn : 0 ≤ eulerSeq N := by
    have h1N := (hdiff 1 N le_rfl hN1).1
    rw [h1, Nat.cast_one, inv_one] at h1N
    have hN_inv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  obtain ⟨hd1, hd2⟩ := hdiff m N hm hmN
  have hN_inv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  refine ⟨hN_nn, hN_le1, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Unconditional ZFC asymptotic `∑_{d = 1}^u (-μ(d) log d) / d = 1 + O_B((log u)^{-B})`
    proved elementarily from `ProgressionDecay.ordinary OddProgressions.unconditional_progressions`. -/
theorem ordinary_log_asymptotic {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u : ℕ in atTop,
      |ordLog u - 1| ≤ C / (Real.log (u : ℝ)) ^ B := by
  have hdecay := ProgressionDecay.ordinary OddProgressions.unconditional_progressions
  obtain ⟨K₀, hK₀, hord⟩ := hdecay (B + 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hord
  refine ⟨4 + 9 * K₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 9),
    SquareScales.margin B 1 zero_lt_one, absorb B] with u huN hmarg hv
  obtain ⟨_, hl, _⟩ := hv
  have hu9 : 9 ≤ u := (le_max_right _ _).trans huN
  have hu1 : 1 ≤ u := by omega
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu1
  have hlog_pos : 0 < Real.log (u : ℝ) := by linarith
  let N := u * (u + 1)
  have hu_le_N : u ≤ N := Nat.le_mul_of_pos_right u (Nat.succ_pos u)
  have hN1 : 1 ≤ N := Nat.mul_pos hu1 (Nat.succ_pos u)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  let θ : ℝ := K₀ / (Real.log (u : ℝ)) ^ (B + 2)
  have hθ_nn : 0 ≤ θ := by unfold θ; positivity
  have hwin : ∀ t ∈ Icc u N, |CoprimeKernel.ordinary t| ≤ θ := by
    intro t ht
    have htu : u ≤ t := (mem_Icc.mp ht).1
    have htN₀ : N₀ ≤ t := ((le_max_left _ _).trans huN).trans htu
    have hlog_le : Real.log (u : ℝ) ≤ Real.log (t : ℝ) :=
      Real.log_le_log hu_pos (by exact_mod_cast htu)
    exact (hN₀ t htN₀).trans (div_le_div_of_nonneg_left hK₀
      (Real.rpow_pos_of_pos hlog_pos _) (Real.rpow_le_rpow hlog_pos.le hlog_le (by linarith)))
  have hexact := mobius_harm_exact hN1
  have hIcc_split : Icc 1 N = Icc 1 u ∪ Icc (u + 1) N := by
    ext d; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 u) (Icc (u + 1) N) :=
    disjoint_left.mpr fun d h1 h2 => by
      have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  rw [hIcc_split, sum_union hdisj] at hexact
  -- 1. Upper sum `u + 1 ≤ d ≤ N`: swap `(d, k)` -> `1 ≤ k ≤ u`, `u + 1 ≤ d ≤ N / k`
  have hupper_bd : |∑ d ∈ Icc (u + 1) N, ((moebius d : ℝ) / (d : ℝ)) * harm (N / d)| ≤
      2 * θ * (1 + Real.log (u : ℝ)) := by
    have hswap : (∑ d ∈ Icc (u + 1) N, ((moebius d : ℝ) / (d : ℝ)) * harm (N / d)) =
        ∑ k ∈ Icc 1 u, (k : ℝ)⁻¹ * (CoprimeKernel.ordinary (N / k) - CoprimeKernel.ordinary u) := by
      unfold harm
      simp_rw [mul_sum]
      calc (∑ d ∈ Icc (u + 1) N, ∑ k ∈ Icc 1 (N / d), ((moebius d : ℝ) / (d : ℝ)) * (k : ℝ)⁻¹)
          = ∑ p ∈ (Icc (u + 1) N ×ˢ Icc 1 u).filter (fun p => p.1 * p.2 ≤ N),
              ((moebius p.1 : ℝ) / (p.1 : ℝ)) * (p.2 : ℝ)⁻¹ := by
            rw [(sum_sigma (Icc (u + 1) N) (fun d => Icc 1 (N / d))
              (fun z => ((moebius z.1 : ℝ) / (z.1 : ℝ)) * (z.2 : ℝ)⁻¹)).symm]
            refine sum_bij (fun z _ => (z.1, z.2)) ?_ ?_ ?_ ?_
            · intro z hz
              obtain ⟨hd, hk⟩ := mem_sigma.mp hz
              obtain ⟨hd_lo, hd_hi⟩ := mem_Icc.mp hd
              obtain ⟨hk_lo, hk_hi⟩ := mem_Icc.mp hk
              have hprod : z.1 * z.2 ≤ N := by
                rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hk_hi
              have hk_le_u : z.2 ≤ u := by
                by_contra hgt
                have : (u + 1) * (u + 1) ≤ z.1 * z.2 := Nat.mul_le_mul hd_lo (by omega)
                dsimp [N] at hprod; nlinarith
              exact mem_filter.mpr ⟨mem_product.mpr ⟨hd, mem_Icc.mpr ⟨hk_lo, hk_le_u⟩⟩, hprod⟩
            · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              dsimp at h1 h2; subst h1; subst h2; rfl
            · rintro ⟨d, k⟩ hp
              obtain ⟨hpr, hprod⟩ := mem_filter.mp hp
              obtain ⟨hd, hk⟩ := mem_product.mp hpr
              have hd_pos : 0 < d := by have := (mem_Icc.mp hd).1; omega
              exact ⟨⟨d, k⟩, mem_sigma.mpr ⟨hd, mem_Icc.mpr
                ⟨(mem_Icc.mp hk).1, (Nat.le_div_iff_mul_le hd_pos).mpr (by rwa [mul_comm])⟩⟩, rfl⟩
            · intro _ _; rfl
        _ = ∑ k ∈ Icc 1 u, (k : ℝ)⁻¹ * ∑ d ∈ Icc (u + 1) (N / k), ((moebius d : ℝ) / (d : ℝ)) := by
            symm
            simp_rw [mul_sum]
            rw [(sum_sigma (Icc 1 u) (fun k => Icc (u + 1) (N / k))
              (fun z => (z.1 : ℝ)⁻¹ * ((moebius z.2 : ℝ) / (z.2 : ℝ)))).symm]
            refine sum_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_ ?_
            · intro z hz
              obtain ⟨hk, hd⟩ := mem_sigma.mp hz
              obtain ⟨hk1, hku⟩ := mem_Icc.mp hk
              obtain ⟨hd_lo, hd_hi⟩ := mem_Icc.mp hd
              have hprod : z.2 * z.1 ≤ N := (Nat.le_div_iff_mul_le hk1).mp hd_hi
              exact mem_filter.mpr ⟨mem_product.mpr
                ⟨mem_Icc.mpr ⟨hd_lo, (Nat.le_mul_of_pos_right z.2 hk1).trans hprod⟩, hk⟩, hprod⟩
            · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1; subst h2; rfl
            · rintro ⟨d, k⟩ hp
              obtain ⟨hpr, hprod⟩ := mem_filter.mp hp
              obtain ⟨hd, hk⟩ := mem_product.mp hpr
              exact ⟨⟨k, d⟩, mem_sigma.mpr ⟨hk, mem_Icc.mpr
                ⟨(mem_Icc.mp hd).1, (Nat.le_div_iff_mul_le (mem_Icc.mp hk).1).mpr hprod⟩⟩, rfl⟩
            · intro _ _; exact mul_comm _ _
        _ = _ := by
            refine sum_congr rfl fun k hk => ?_
            congr 1
            have hk1 := (mem_Icc.mp hk).1
            have hku := (mem_Icc.mp hk).2
            have hu_le : u ≤ N / k := by
              rw [Nat.le_div_iff_mul_le hk1]
              dsimp [N]
              calc u * k ≤ u * u := Nat.mul_le_mul_left u hku
                _ ≤ u * (u + 1) := Nat.mul_le_mul_left u (Nat.le_succ u)
            unfold CoprimeKernel.ordinary
            have hsp : Icc 1 (N / k) = Icc 1 u ∪ Icc (u + 1) (N / k) := by
              ext d; simp only [mem_Icc, mem_union]; omega
            have hd2 : Disjoint (Icc 1 u) (Icc (u + 1) (N / k)) :=
              disjoint_left.mpr fun d h1 h2 => by
                have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
            rw [hsp, sum_union hd2]; ring
    rw [hswap]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ k ∈ Icc 1 u, |(k : ℝ)⁻¹ * (CoprimeKernel.ordinary (N / k) - CoprimeKernel.ordinary u)|)
        ≤ ∑ k ∈ Icc 1 u, (k : ℝ)⁻¹ * (2 * θ) := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hku⟩ := mem_Icc.mp hk
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hNk_mem : N / k ∈ Icc u N := mem_Icc.mpr
            ⟨(Nat.le_div_iff_mul_le hk1).mpr ((Nat.mul_le_mul_left u hku).trans
              (Nat.mul_le_mul_left u (Nat.le_succ u))), Nat.div_le_self N k⟩
          have hu_mem : u ∈ Icc u N := mem_Icc.mpr ⟨le_rfl, Nat.le_mul_of_pos_right u (Nat.succ_pos u)⟩
          exact (abs_sub _ _).trans ((add_le_add (hwin _ hNk_mem) (hwin _ hu_mem)).trans_eq (by ring))
      _ = (2 * θ) * ∑ k ∈ Icc 1 u, (k : ℝ)⁻¹ := by rw [← sum_mul, mul_comm]
      _ ≤ 2 * θ * (1 + Real.log (u : ℝ)) :=
          mul_le_mul_of_nonneg_left (DivisorTail.harmonic u) (by positivity)
  -- 2. Lower sum `1 ≤ d ≤ u`: approximate `harm (N / d)` by `Real.log N - Real.log d + eulerSeq N`
  have hlower_approx :
      |(∑ d ∈ Icc 1 u, ((moebius d : ℝ) / (d : ℝ)) * harm (N / d)) -
        ((Real.log (N : ℝ) + eulerSeq N) * CoprimeKernel.ordinary u + ordLog u)| ≤
      4 / ((u : ℝ) + 1) := by
    have hrew : (Real.log (N : ℝ) + eulerSeq N) * CoprimeKernel.ordinary u + ordLog u =
        ∑ d ∈ Icc 1 u, ((moebius d : ℝ) / (d : ℝ)) *
          (Real.log (N : ℝ) - Real.log (d : ℝ) + eulerSeq N) := by
      unfold CoprimeKernel.ordinary ordLog
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    rw [hrew, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper_d : ∀ d ∈ Icc 1 u,
        |((moebius d : ℝ) / (d : ℝ)) * harm (N / d) -
          ((moebius d : ℝ) / (d : ℝ)) * (Real.log (N : ℝ) - Real.log (d : ℝ) + eulerSeq N)| ≤
        4 / (N : ℝ) := by
      intro d hd
      obtain ⟨hd1, hdu⟩ := mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      let m := N / d
      have hm_ge : u + 1 ≤ m := by
        dsimp [m, N]
        rw [Nat.le_div_iff_mul_le hd1]
        exact (Nat.mul_le_mul_left (u + 1) hdu).trans_eq (mul_comm _ _)
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hmN : m ≤ N := Nat.div_le_self N d
      have heul := (eulerSeq_bounds_and_diff hm1 hmN).2.2
      have hlog_div : Real.log (N : ℝ) - Real.log (d : ℝ) = Real.log ((N : ℝ) / (d : ℝ)) :=
        (Real.log_div hN_pos.ne' hd_pos.ne').symm
      have hquot_ge : (m : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self N d
      have hquot_lt : (N : ℝ) / (d : ℝ) ≤ (m : ℝ) + 1 := by
        rw [div_le_iff₀ hd_pos]
        have hlt : N < (m + 1) * d := (Nat.div_lt_iff_lt_mul hd1).mp (Nat.lt_succ_self m)
        exact_mod_cast hlt.le
      have hlog_err : |Real.log (m : ℝ) - Real.log ((N : ℝ) / (d : ℝ))| ≤ (m : ℝ)⁻¹ := by
        have hnn : 0 ≤ Real.log ((N : ℝ) / (d : ℝ)) - Real.log (m : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hm_pos hquot_ge)
        have hhi : Real.log ((N : ℝ) / (d : ℝ)) - Real.log (m : ℝ) ≤ (m : ℝ)⁻¹ := by
          calc Real.log ((N : ℝ) / (d : ℝ)) - Real.log (m : ℝ)
              ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) :=
                sub_le_sub_right (Real.log_le_log (div_pos hN_pos hd_pos) hquot_lt) _
            _ = Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by push_cast; rfl
            _ ≤ (m : ℝ)⁻¹ := (log_succ_sub_bounds hm1).2
        rw [abs_sub_comm, abs_of_nonneg hnn]; exact hhi
      have htot_diff : |harm m - (Real.log (N : ℝ) - Real.log (d : ℝ) + eulerSeq N)| ≤
          2 * (m : ℝ)⁻¹ := by
        rw [hlog_div]
        have hlin : harm m - (Real.log ((N : ℝ) / (d : ℝ)) + eulerSeq N) =
            (eulerSeq m - eulerSeq N) + (Real.log (m : ℝ) - Real.log ((N : ℝ) / (d : ℝ))) := by
          unfold eulerSeq; ring
        rw [hlin]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm (eulerSeq m) (eulerSeq N)]
        linarith
      have hminv : (m : ℝ)⁻¹ ≤ 2 * (d : ℝ) / (N : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hm_pos, div_mul_eq_mul_div, one_le_div hN_pos]
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2m : (N : ℝ) / (d : ℝ) ≤ 2 * (m : ℝ) := by linarith
        exact ((div_le_iff₀ hd_pos).mp h2m).trans_eq (by ring)
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos hd_pos]
      have hmu_le : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      calc (|(moebius d : ℝ)| / (d : ℝ)) *
              |harm m - (Real.log (N : ℝ) - Real.log (d : ℝ) + eulerSeq N)|
          ≤ (1 / (d : ℝ)) * (2 * (2 * (d : ℝ) / (N : ℝ))) :=
            mul_le_mul (div_le_div_of_nonneg_right hmu_le hd_pos.le)
              (htot_diff.trans (mul_le_mul_of_nonneg_left hminv zero_le_two))
              (abs_nonneg _) (by positivity)
        _ = 4 / (N : ℝ) := by field_simp [hd_pos.ne', hN_pos.ne']; ring
    refine (sum_le_sum hper_d).trans ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hN_cast : (N : ℝ) = (u : ℝ) * ((u : ℝ) + 1) := by dsimp [N]; push_cast; ring
    rw [hN_cast]
    exact le_of_eq (by field_simp [hu_pos.ne', show (u : ℝ) + 1 ≠ 0 by positivity]; ring)
  -- 3. Bound `|(Real.log N + eulerSeq N) * ordinary u|` and assemble `|ordLog u - 1|`
  have heulN := eulerSeq_bounds_and_diff le_rfl (show 1 ≤ N from hN1)
  have hlogN_le : Real.log (N : ℝ) ≤ 3 * Real.log (u : ℝ) := by
    have hN_le_u3 : (N : ℝ) ≤ (u : ℝ) ^ 3 := by
      dsimp [N]; push_cast
      have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
      calc (u : ℝ) * ((u : ℝ) + 1) ≤ (u : ℝ) * (2 * (u : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hu_pos.le
        _ ≤ (u : ℝ) * ((u : ℝ) * (u : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 hu_pos.le) hu_pos.le
        _ = (u : ℝ) ^ 3 := by ring
    calc Real.log (N : ℝ) ≤ Real.log ((u : ℝ) ^ 3) := Real.log_le_log hN_pos hN_le_u3
      _ = 3 * Real.log (u : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hord_u : |CoprimeKernel.ordinary u| ≤ θ :=
    hwin u (mem_Icc.mpr ⟨le_rfl, Nat.le_mul_of_pos_right u (Nat.succ_pos u)⟩)
  have hmid_bd : |(Real.log (N : ℝ) + eulerSeq N) * CoprimeKernel.ordinary u| ≤
      (3 * Real.log (u : ℝ) + 1) * θ := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hlogN_nn heulN.1)]
    exact mul_le_mul (by linarith [heulN.2.1]) hord_u (abs_nonneg _) (by positivity)
  have htot_theta : |ordLog u - 1| ≤ 4 / ((u : ℝ) + 1) + 9 * Real.log (u : ℝ) * θ := by
    obtain ⟨ha1, ha2⟩ := abs_le.mp hlower_approx
    obtain ⟨hb1, hb2⟩ := abs_le.mp hupper_bd
    obtain ⟨hc1, hc2⟩ := abs_le.mp hmid_bd
    have hsum_coef : (3 * Real.log (u : ℝ) + 1) * θ + 2 * θ * (1 + Real.log (u : ℝ)) ≤
        9 * Real.log (u : ℝ) * θ := by
      have : (1 : ℝ) ≤ Real.log (u : ℝ) := hl
      nlinarith only [this, hθ_nn]
    rw [abs_le]
    constructor <;> linarith
  refine htot_theta.trans ?_
  rw [add_div]
  refine add_le_add ?_ ?_
  · have hLB := Real.rpow_pos_of_pos hlog_pos B
    rw [div_le_div_iff₀ (by positivity) hLB]
    rw [SquareScales.root, Real.rpow_one] at hmarg
    have h1 : (Real.log (u : ℝ)) ^ B ≤ (u : ℝ) + 1 := by linarith
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · dsimp [θ]
    have hLB := Real.rpow_pos_of_pos hlog_pos B
    have hsp : (Real.log (u : ℝ)) ^ (B + 2) =
        (Real.log (u : ℝ)) ^ B * Real.log (u : ℝ) * Real.log (u : ℝ) := by
      rw [show B + 2 = B + 1 + 1 by ring, Real.rpow_add_one hlog_pos.ne',
        Real.rpow_add_one hlog_pos.ne']
    rw [hsp]
    have hdiv1 : 9 * Real.log (u : ℝ) * (K₀ / ((Real.log (u : ℝ)) ^ B * Real.log (u : ℝ) * Real.log (u : ℝ))) =
        (9 * K₀ / (Real.log (u : ℝ)) ^ B) / Real.log (u : ℝ) := by
      field_simp [hlog_pos.ne', hLB.ne']; ring
    rw [hdiv1]
    exact div_le_self (by positivity) hl

/- ### 4. The `m`-Smooth Convolution Kernel `H1`, `plainInv`, `logInv`, and Radical LCM Sum -/

def G1 (m : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.Coprime m then (moebius n : ℝ) else 0
  map_zero' := by simp

def factor1 (m p : ℕ) : ℝ := if p ∣ m then 1 else 0

def H1 (m : ℕ) : ArithmeticFunction ℝ := prodPrimeFactors (factor1 m)

theorem g1_mult (m : ℕ) : IsMultiplicative (G1 m) := by
  constructor
  · simp [G1]
  intro a b hab
  dsimp [G1]
  by_cases ha : Nat.Coprime a m
  · by_cases hb : Nat.Coprime b m
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb,
        isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul]
    · rw [if_neg (fun h => hb (Nat.coprime_mul_iff_left.mp h).2), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha (Nat.coprime_mul_iff_left.mp h).1), if_neg ha, zero_mul]

theorem euler1 (m : ℕ) : H1 m = G1 m * (zeta : ArithmeticFunction ℝ) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (IsMultiplicative.prodPrimeFactors (factor1 m)) _
    ((g1_mult m).mul isMultiplicative_zeta.natCast)).mpr
  intro p i hp
  by_cases hi : i = 0
  · simp [hi, H1, G1]
  have hn := pow_ne_zero i hp.ne_zero
  rw [prodPrimeFactors_apply hn, Nat.primeFactors_prime_pow hi hp,
    prod_singleton, coe_mul_zeta_apply]
  have he : ({1, p} : Finset ℕ) ⊆ (p ^ i).divisors := by
    intro d hd; rw [Nat.mem_divisors]
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨one_dvd _, hn⟩
    · exact ⟨dvd_pow_self _ hi, hn⟩
  have hs : (∑ d ∈ ({1, p} : Finset ℕ), G1 m d) = ∑ d ∈ (p ^ i).divisors, G1 m d := by
    apply sum_subset he
    intro d hd h
    have hns : ¬ Squarefree d := by
      intro hsf
      have ht := (hsf.dvd_pow_iff_dvd hi).mp (Nat.mem_divisors.mp hd).1
      exact h (by simpa only [mem_insert, mem_singleton] using hp.eq_one_or_self_of_dvd d ht)
    simp [G1, moebius_eq_zero_of_not_squarefree hns]
  rw [← hs, sum_pair (Ne.symm hp.ne_one)]
  dsimp [G1, factor1]
  by_cases hpm : p ∣ m
  · rw [if_pos (Nat.coprime_one_left m), if_neg (fun h1 => hp.coprime_iff_not_dvd.mp h1 hpm),
      if_pos hpm, moebius_apply_one]; norm_num
  · rw [if_pos (Nat.coprime_one_left m), if_pos (hp.coprime_iff_not_dvd.mpr hpm),
      if_neg hpm, moebius_apply_one, moebius_apply_prime hp]; norm_num

theorem invert1 (m : ℕ) : H1 m * (moebius : ArithmeticFunction ℝ) = G1 m := by
  rw [euler1, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

theorem H1_apply_of_pos (m : ℕ) {n : ℕ} (hn : 0 < n) :
    H1 m n = if ∀ p ∈ n.primeFactors, p ∣ m then 1 else 0 := by
  unfold H1
  rw [prodPrimeFactors_apply hn.ne']
  unfold factor1
  by_cases hall : ∀ p ∈ n.primeFactors, p ∣ m
  · rw [if_pos hall]
    exact prod_eq_one fun p hp => if_pos (hall p hp)
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨p, hp, hnp⟩ := hall
    exact prod_eq_zero hp (if_neg hnp)

theorem H1_bounds (m : ℕ) {n : ℕ} (hn : 0 < n) : 0 ≤ H1 m n ∧ H1 m n ≤ 1 := by
  rw [H1_apply_of_pos m hn]
  split_ifs <;> constructor <;> norm_num

theorem H1_sqrt_sum_le {m u X : ℕ} (hm : 0 < m) (hu : u ≤ X) :
    (∑ d ∈ Icc 1 u, H1 m d / Real.sqrt (d : ℝ)) ≤
      ((exceptional m).card : ℝ) * (1 + Real.log (X : ℝ)) := by
  let B_box := exceptional m ×ˢ Icc 1 u
  let S_sm := (Icc 1 u).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ m)
  have heq_sm : (∑ d ∈ Icc 1 u, H1 m d / Real.sqrt (d : ℝ)) =
      ∑ d ∈ S_sm, (1 : ℝ) / Real.sqrt (d : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    rw [H1_apply_of_pos m (mem_Icc.mp hd).1]
    split_ifs <;> simp
  rw [heq_sm]
  have hpt : ∀ d ∈ S_sm,
      (1 : ℝ) / Real.sqrt (d : ℝ) ≤
        ∑ z ∈ B_box, if z.2 ^ 2 * z.1 = d then (z.2 : ℝ)⁻¹ else 0 := by
    intro d hd
    obtain ⟨hdI, hH⟩ := mem_filter.mp hd
    obtain ⟨hd1, hdu⟩ := mem_Icc.mp hdI
    obtain ⟨a, b, ha, hb, he, hsa⟩ := Nat.sq_mul_squarefree_of_pos hd1
    have ha_mem : a ∈ exceptional m := by
      have hsh : KernelSupport.shared m a = a := by
        unfold KernelSupport.shared
        have hfilt : a.primeFactors.filter (fun p => p ∣ 2 * m) = a.primeFactors := by
          refine filter_true_of_mem fun p hp => ?_
          have hpd : p ∈ d.primeFactors :=
            Nat.primeFactors_mono (he ▸ dvd_mul_left a (b ^ 2)) (by omega : d ≠ 0) hp
          exact dvd_mul_of_dvd_right (hH p hpd) 2
        rw [hfilt, Nat.prod_primeFactors_of_squarefree hsa]
      rw [← hsh]
      exact KernelSupport.shared_mem hm a
    have hb_le : b ≤ u :=
      (Nat.le_of_dvd hd1 (he ▸ dvd_mul_of_dvd_left (dvd_pow_self b (by decide)) a)).trans hdu
    have hz_mem : (a, b) ∈ B_box := mem_product.mpr ⟨ha_mem, mem_Icc.mpr ⟨hb, hb_le⟩⟩
    have hle_b : (1 : ℝ) / Real.sqrt (d : ℝ) ≤ (b : ℝ)⁻¹ := by
      rw [one_div]
      refine inv_anti₀ (by exact_mod_cast hb) ?_
      rw [← Real.sqrt_sq (Nat.cast_nonneg b)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (he ▸ Nat.le_mul_of_pos_right (b ^ 2) ha : b ^ 2 ≤ d))
    refine hle_b.trans ?_
    have hs_le := single_le_sum
      (f := fun z : ℕ × ℕ => if z.2 ^ 2 * z.1 = d then (z.2 : ℝ)⁻¹ else 0)
      (fun z _ => by dsimp only; split_ifs <;> positivity) hz_mem
    dsimp only at hs_le
    rwa [if_pos he] at hs_le
  calc (∑ d ∈ S_sm, (1 : ℝ) / Real.sqrt (d : ℝ))
      ≤ ∑ d ∈ S_sm, ∑ z ∈ B_box, if z.2 ^ 2 * z.1 = d then (z.2 : ℝ)⁻¹ else 0 :=
        sum_le_sum hpt
    _ = ∑ z ∈ B_box, ∑ d ∈ S_sm, if z.2 ^ 2 * z.1 = d then (z.2 : ℝ)⁻¹ else 0 := sum_comm
    _ ≤ ∑ z ∈ B_box, (z.2 : ℝ)⁻¹ := by
        refine sum_le_sum fun z _ => ?_
        rw [sum_ite_eq]; split_ifs <;> [exact le_rfl; positivity]
    _ = ((exceptional m).card : ℝ) * ∑ b ∈ Icc 1 u, (b : ℝ)⁻¹ := by
        dsimp [B_box]; rw [sum_product]; simp only [sum_const, nsmul_eq_mul]
    _ ≤ ((exceptional m).card : ℝ) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (KernelMass.harmonic_le hu) (Nat.cast_nonneg _)

def plainInv (m u : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 u).filter (fun n => Nat.Coprime n m), (moebius n : ℝ) / (n : ℝ)

def logInv (m u : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 u).filter (fun n => Nat.Coprime n m),
    -(moebius n : ℝ) * Real.log (n : ℝ) / (n : ℝ)

theorem plainInv_transfer (m u : ℕ) :
    plainInv m u = ∑ d ∈ Icc 1 u, (H1 m d / (d : ℝ)) * CoprimeKernel.ordinary (u / d) := by
  have hpt : ∀ n ∈ Icc 1 u,
      (if n.Coprime m then (moebius n : ℝ) / (n : ℝ) else 0) =
        ∑ d ∈ n.divisors, (H1 m d / (d : ℝ)) * ((moebius (n / d) : ℝ) / ((n / d : ℕ) : ℝ)) := by
    intro n _hn
    have he := congrArg (fun f : ArithmeticFunction ℝ => f n) (invert1 m)
    dsimp only at he
    simp only [mul_apply, intCoe_apply] at he
    rw [Nat.sum_divisorsAntidiagonal (fun d k => H1 m d * (moebius k : ℝ))] at he
    have h1 : (if n.Coprime m then (moebius n : ℝ) / (n : ℝ) else 0) = G1 m n / (n : ℝ) := by
      dsimp [G1]; split_ifs <;> simp
    rw [h1, ← he, sum_div]
    refine sum_congr rfl fun d hd => ?_
    rw [div_mul_div_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  unfold plainInv CoprimeKernel.ordinary
  rw [sum_filter, sum_congr rfl hpt,
    CoprimeKernel.exchange u (fun d k => (H1 m d / (d : ℝ)) * ((moebius k : ℝ) / (k : ℝ)))]
  exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm

theorem logInv_transfer (m u : ℕ) :
    logInv m u =
      (∑ d ∈ Icc 1 u, (H1 m d / (d : ℝ)) * ordLog (u / d)) -
      (∑ d ∈ Icc 1 u, (H1 m d * Real.log (d : ℝ) / (d : ℝ)) * CoprimeKernel.ordinary (u / d)) := by
  have hpt : ∀ n ∈ Icc 1 u,
      (if n.Coprime m then -(moebius n : ℝ) * Real.log (n : ℝ) / (n : ℝ) else 0) =
        ∑ d ∈ n.divisors,
          ((H1 m d / (d : ℝ)) * (-(moebius (n / d) : ℝ) * Real.log ((n / d : ℕ) : ℝ) / ((n / d : ℕ) : ℝ)) -
           (H1 m d * Real.log (d : ℝ) / (d : ℝ)) * ((moebius (n / d) : ℝ) / ((n / d : ℕ) : ℝ))) := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    have he := congrArg (fun f : ArithmeticFunction ℝ => f n) (invert1 m)
    dsimp only at he
    simp only [mul_apply, intCoe_apply] at he
    rw [Nat.sum_divisorsAntidiagonal (fun d k => H1 m d * (moebius k : ℝ))] at he
    have h1 : (if n.Coprime m then -(moebius n : ℝ) * Real.log (n : ℝ) / (n : ℝ) else 0) =
        -(G1 m n) * Real.log (n : ℝ) / (n : ℝ) := by
      dsimp [G1]; split_ifs <;> simp
    rw [h1, ← he, ← sum_neg_distrib, sum_mul, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn1
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd_pos
    have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hlog : Real.log (n : ℝ) = Real.log (d : ℝ) + Real.log ((n / d : ℕ) : ℝ) := by
      rw [← hmul, Real.log_mul (by positivity) (by positivity)]
    rw [hlog, ← hmul]
    field_simp [show (d : ℝ) ≠ 0 by positivity, show ((n / d : ℕ) : ℝ) ≠ 0 by positivity]
    ring
  unfold logInv ordLog CoprimeKernel.ordinary
  rw [sum_filter, sum_congr rfl hpt]
  simp_rw [sum_sub_distrib]
  rw [CoprimeKernel.exchange u (fun d k => (H1 m d / (d : ℝ)) * (-(moebius k : ℝ) * Real.log (k : ℝ) / (k : ℝ))),
    CoprimeKernel.exchange u (fun d k => (H1 m d * Real.log (d : ℝ) / (d : ℝ)) * ((moebius k : ℝ) / (k : ℝ)))]
  congr 1 <;> exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm

theorem exceptional_scaled_pow4 {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X m : ℕ, 2 ≤ X → 0 < m → m ≤ X ^ 4 →
      ((exceptional m).card : ℝ) ≤ C * root X (η / 32) := by
  obtain ⟨C, hc, h⟩ := ExceptionalCount.count (show (0 : ℝ) < η / 160 by positivity)
  refine ⟨C, hc, fun X m hx hm hu => (h m hm).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  have hk : 2 * m ≤ X ^ 5 := by
    rw [show X ^ 5 = X * X ^ 4 by ring]; exact Nat.mul_le_mul hx hu
  have he : (↑(2 * m : ℕ) : ℝ) ≤ (X : ℝ) ^ 5 := by exact_mod_cast hk
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) he (by positivity : (0 : ℝ) ≤ η / 160)).trans ?_
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), root]
  exact le_of_eq (by congr 1; push_cast; ring)

theorem quotient_any_eta {η : ℝ} (hη : 0 < η) {X u d : ℕ} (hx : 1 ≤ X)
    (hD : 2 ≤ root X (η / 4)) (hu : root X η ≤ u) (hd : 0 < d) (hd' : (d : ℝ) ≤ root X (η / 4)) :
    root X (η / 2) ≤ ((u / d : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hp : (0 : ℝ) < X := by linarith
  have hq : 1 ≤ root X (η / 2) := Real.one_le_rpow h1 (by positivity)
  let k := ⌊root X (η / 2)⌋₊ + 1
  have hk : (k : ℝ) ≤ root X (η / 2) * root X (η / 4) := by
    unfold k; rw [Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.floor_le (show 0 ≤ root X (η / 2) by linarith)]
  have hv : (k : ℝ) * d ≤ (u : ℝ) := by
    refine (mul_le_mul hk hd' (Nat.cast_nonneg _) (by nlinarith)).trans (le_trans ?_ hu)
    unfold root
    have hsum : η / 2 + η / 4 + η / 4 = η := by ring
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, hsum]
  have ht := (Nat.le_div_iff_mul_le hd).mpr (show k * d ≤ u by exact_mod_cast hv)
  refine le_trans ?_ (show (k : ℝ) ≤ ((u / d : ℕ) : ℝ) by exact_mod_cast ht)
  unfold k; rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem fn_at_scale_any_eta (F : ℕ → ℝ) {η c K : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hk : 0 ≤ K)
    (he : ∀ᶠ n : ℕ in atTop, |F n| ≤ K / (Real.log n) ^ c) :
    ∀ᶠ X : ℕ in atTop, ∀ u d : ℕ, root X η ≤ u → 0 < d →
      (d : ℝ) ≤ root X (η / 4) → |F (u / d)| ≤ K * (2 / η) ^ c / (Real.log X) ^ c := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hr := ((tendsto_rpow_atTop (show (0 : ℝ) < η / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (N : ℝ))
  filter_upwards [hr, margin 0 (η / 4) (by positivity), eventually_ge_atTop 2] with X hn hm hx
  rw [Real.rpow_zero] at hm
  intro u d hu hd hd'
  have hv := quotient_any_eta hη (by omega : 1 ≤ X) (by linarith) hu hd hd'
  have ht : (N : ℝ) ≤ ((u / d : ℕ) : ℝ) := le_trans hn hv
  refine (hN (u / d) (by exact_mod_cast ht)).trans ?_
  have hp : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hl := Real.log_pos hp
  have h0 : (0 : ℝ) < X := by linarith
  have hg := Real.log_le_log (Real.rpow_pos_of_pos h0 (η / 2)) hv
  rw [Real.log_rpow h0] at hg
  have h1 : 0 < (η / 2) * Real.log X := by positivity
  have h2 : (η / 2) * Real.log X ≤ Real.log ((u / d : ℕ) : ℝ) := hg
  refine le_trans (div_le_div_of_nonneg_left hk (Real.rpow_pos_of_pos h1 c)
    (Real.rpow_le_rpow h1.le h2 hc.le)) ?_
  have hmul_rp : ((η / 2) * Real.log X) ^ c = (η / 2) ^ c * (Real.log X) ^ c :=
    Real.mul_rpow (by positivity) hl.le
  have hinv_rp : ((η / 2) ^ c)⁻¹ = (2 / η) ^ c := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hmul_rp, div_mul_eq_div_div, div_eq_mul_inv K, hinv_rp]

/-- Uniform absolute convolution bound on `∑_{d=1}^u |(H1 m d / d) * ordinary (u / d)|`,
    powering both `plainInv_uniform_any_eta` and `logInv_uniform_any_eta`. -/
theorem plainInv_abs_sum_uniform_any_eta {η A : ℝ} (hη : 0 < η) (ha : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℕ in atTop, ∀ m u : ℕ, 0 < m → m ≤ X ^ 4 →
      root X η ≤ u → u ≤ X →
      (∑ d ∈ Icc 1 u, |(H1 m d / (d : ℝ)) * CoprimeKernel.ordinary (u / d)|) ≤
        M / (Real.log (X : ℝ)) ^ (A + 3) := by
  have hdecay := ProgressionDecay.ordinary OddProgressions.unconditional_progressions
  obtain ⟨K, hk, hk'⟩ := hdecay (A + 4) (by linarith)
  obtain ⟨C, hc, hc'⟩ := exceptional_scaled_pow4 hη
  refine ⟨2 * K * (2 / η) ^ (A + 4) + 4 * C, by positivity, ?_⟩
  filter_upwards [fn_at_scale_any_eta CoprimeKernel.ordinary hη (by linarith : 0 < A + 4) hk hk',
    ranges ha, margin (A + 5) (η / 16) (by positivity), eventually_ge_atTop 2]
    with X hs hr ht hx m u hm hm' hu hu'
  have hl : 1 ≤ Real.log (X : ℝ) := hr.1
  have hp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hg : 0 < Real.log (X : ℝ) := by linarith
  let D : ℝ := root X (η / 4)
  have hD : 0 < D := by unfold D root; positivity
  have hsqD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  let ε : ℝ := K * (2 / η) ^ (A + 4) / (Real.log (X : ℝ)) ^ (A + 4)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hsplit_d : ∀ d ∈ Icc 1 u,
      |(H1 m d / (d : ℝ)) * CoprimeKernel.ordinary (u / d)| ≤
        ε * (d : ℝ)⁻¹ + (H1 m d / Real.sqrt (d : ℝ)) * ((1 + Real.log (X : ℝ)) / Real.sqrt D) := by
    intro d hd
    have hd1 := (mem_Icc.mp hd).1
    have hH_b := H1_bounds m hd1
    have hH_nn : 0 ≤ H1 m d := hH_b.1
    rcases le_total (d : ℝ) D with hh | hh
    · refine le_add_of_le_of_nonneg ?_
        (mul_nonneg (div_nonneg hH_nn (Real.sqrt_nonneg _)) (div_nonneg (by linarith) hsqD_pos.le))
      rw [abs_mul, abs_div, abs_of_nonneg hH_b.1, abs_of_nonneg (Nat.cast_nonneg d), mul_comm ε]
      exact mul_le_mul (by rw [← one_div]; exact div_le_div_of_nonneg_right hH_b.2 (Nat.cast_nonneg d))
        (hs u d hu hd1 hh) (abs_nonneg _) (by positivity)
    · refine le_add_of_nonneg_of_le (mul_nonneg hε (by positivity)) ?_
      have htr := KernelTransfer.trivial_bound ((Nat.div_le_self u d).trans hu')
      have hsq_le := Real.sqrt_le_sqrt hh
      rw [abs_mul, abs_div, abs_of_nonneg hH_b.1, abs_of_nonneg (Nat.cast_nonneg d)]
      calc (H1 m d / (d : ℝ)) * |CoprimeKernel.ordinary (u / d)|
          ≤ (H1 m d / (d : ℝ)) * (1 + Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left htr (div_nonneg hH_b.1 (Nat.cast_nonneg d))
        _ ≤ (H1 m d / (d : ℝ)) * (1 + Real.log (X : ℝ)) * (Real.sqrt (d : ℝ) / Real.sqrt D) :=
            le_mul_of_one_le_right
              (mul_nonneg (div_nonneg hH_nn (Nat.cast_nonneg d)) (by linarith))
              ((one_le_div hsqD_pos).mpr hsq_le)
        _ = (H1 m d / Real.sqrt (d : ℝ)) * ((1 + Real.log (X : ℝ)) / Real.sqrt D) := by
            have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
            have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
            have hsq_d : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
              Real.mul_self_sqrt hd_pos.le
            rw [div_mul_eq_mul_div, div_mul_div_comm, div_mul_div_comm,
              div_eq_div_iff (mul_ne_zero hd_pos.ne' hsqD_pos.ne')
                (mul_ne_zero hs_pos.ne' hsqD_pos.ne')]
            linear_combination (H1 m d * (1 + Real.log (X : ℝ)) * Real.sqrt D) * hsq_d
  refine (sum_le_sum hsplit_d).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  conv_rhs => rw [add_div]
  refine add_le_add ?_ ?_
  · have hharm := mul_le_mul_of_nonneg_left (KernelMass.harmonic_le hu') hε
    refine hharm.trans ?_
    dsimp [ε]
    have he : (Real.log (X : ℝ)) ^ (A + 4) = (Real.log (X : ℝ)) ^ (A + 3) * Real.log (X : ℝ) := by
      rw [← Real.rpow_add_one hg.ne' (A + 3)]; congr 1; ring
    have h12 : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left h12 hε).trans ?_
    dsimp [ε]
    rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  · have hH_sum := mul_le_mul_of_nonneg_right (H1_sqrt_sum_le hm hu')
      (show 0 ≤ (1 + Real.log (X : ℝ)) / Real.sqrt D by positivity)
    refine hH_sum.trans ?_
    have hsqrtD : Real.sqrt D = root X (η / 32) * root X (η / 32) * root X (η / 16) := by
      dsimp [D]; unfold root
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1; ring
    have hcard := hc' X m hx hm hm'
    have hr32_pos : 0 < root X (η / 32) := by unfold root; positivity
    have hr16_pos : 0 < root X (η / 16) := by unfold root; positivity
    have hr32_ge1 : 1 ≤ root X (η / 32) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
    have h1L : (1 + Real.log (X : ℝ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by nlinarith
    have hstep1 : ((exceptional m).card : ℝ) * (1 + Real.log (X : ℝ)) *
        ((1 + Real.log (X : ℝ)) / Real.sqrt D) ≤
        4 * C * (Real.log (X : ℝ)) ^ 2 / root X (η / 16) := by
      rw [mul_div_assoc', mul_assoc ((exceptional m).card : ℝ), ← sq, hsqrtD]
      have hden_ge : root X (η / 32) * 1 * root X (η / 16) ≤
          root X (η / 32) * root X (η / 32) * root X (η / 16) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr32_ge1 hr32_pos.le) hr16_pos.le
      calc ((exceptional m).card : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 /
              (root X (η / 32) * root X (η / 32) * root X (η / 16))
          ≤ (C * root X (η / 32)) * (4 * (Real.log (X : ℝ)) ^ 2) /
              (root X (η / 32) * 1 * root X (η / 16)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hcard h1L (sq_nonneg _) (by positivity))
              (by positivity) hden_ge
        _ = 4 * C * (Real.log (X : ℝ)) ^ 2 / root X (η / 16) := by
            field_simp [hr32_pos.ne', hr16_pos.ne']; ring
    refine hstep1.trans ?_
    have hpow_add : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (A + 3) =
        (Real.log (X : ℝ)) ^ (A + 5) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hg]; congr 1; push_cast; ring
    rw [div_le_div_iff₀ hr16_pos (by positivity), mul_assoc, hpow_add]
    have hmul_ht := mul_le_mul_of_nonneg_left ht hc
    have hcr_nn : 0 ≤ C * root X (η / 16) := mul_nonneg hc hr16_pos.le
    linarith only [hmul_ht, hcr_nn]

/-- Unconditional ZFC uniform cancellation of `plainInv m u = ∑_{n ≤ u, (n, m)=1} μ(n)/n`
    across arbitrary small exponent `0 < η` and modulus `0 < m ≤ X^4`. -/
theorem plainInv_uniform_any_eta {η A : ℝ} (hη : 0 < η) (ha : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℕ in atTop, ∀ m u : ℕ, 0 < m → m ≤ X ^ 4 →
      root X η ≤ u → u ≤ X → |plainInv m u| ≤ M / (Real.log (X : ℝ)) ^ (A + 3) := by
  obtain ⟨M, hM0, hM⟩ := plainInv_abs_sum_uniform_any_eta hη ha
  refine ⟨M, hM0, ?_⟩
  filter_upwards [hM] with X hX m u hm hm' hu hu'
  rw [plainInv_transfer]
  exact (abs_sum_le_sum_abs _ _).trans (hX m u hm hm' hu hu')

/-- Exact finite Euler-product powerset identity: for any finite set `F` of primes and any `g : ℕ → ℝ`,
    `∑ s ∈ F.powerset, ∏ p ∈ s, g p = ∏ p ∈ F, (1 + g p)`. -/
theorem sum_powerset_prod_one_add (F : Finset ℕ) (g : ℕ → ℝ) :
    (∑ s ∈ F.powerset, ∏ p ∈ s, g p) = ∏ p ∈ F, (1 + g p) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [powerset_insert, sum_union (Finset.disjoint_left.mpr fun s h1 h2 => by
      have ha_nmem : a ∉ s := fun has => ha (mem_powerset.mp h1 has)
      obtain ⟨s', _, rfl⟩ := mem_image.mp h2
      exact ha_nmem (mem_insert_self a s')),
      sum_image (fun s₁ hs₁ s₂ hs₂ h => by
        have h1 : a ∉ s₁ := fun has => ha (mem_powerset.mp hs₁ has)
        have h2 : a ∉ s₂ := fun has => ha (mem_powerset.mp hs₂ has)
        have her := congrArg (fun u => u.erase a) h
        dsimp at her
        rwa [erase_insert h1, erase_insert h2] at her)]
    have hins : (∑ s ∈ t.powerset, ∏ p ∈ insert a s, g p) =
        g a * ∑ s ∈ t.powerset, ∏ p ∈ s, g p := by
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [prod_insert (fun has => ha (mem_powerset.mp hs has))]
    rw [hins, ih, prod_insert ha]; ring

/-- Bijection between `m.primeFactors.powerset` and `m.divisors.filter Squarefree` for `0 < m`. -/
theorem squarefree_divisors_eq_powerset_image {m : ℕ} (hm : 0 < m) :
    m.divisors.filter Squarefree =
      m.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
  ext q₀
  simp only [mem_filter, Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hsf⟩
    refine ⟨q₀.primeFactors, Nat.primeFactors_mono hdvd hm.ne',
      Nat.prod_primeFactors_of_squarefree hsf⟩
  · rintro ⟨s, hs, rfl⟩
    have hsf_s : Squarefree (∏ p ∈ s, p) := by
      induction s using Finset.induction_on with
      | empty => simpa using squarefree_one
      | @insert a t ha ih =>
        have ha_pr : a.Prime := Nat.prime_of_mem_primeFactors (hs (mem_insert_self a t))
        have ht_sub : t ⊆ m.primeFactors := (subset_insert a t).trans hs
        have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          exact (Nat.coprime_primes ha_pr (Nat.prime_of_mem_primeFactors (ht_sub hp))).mpr
            fun heq => ha (heq ▸ hp)
        rw [prod_insert ha]
        exact (Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, ih ht_sub⟩
    have hdvd_s : (∏ p ∈ s, p) ∣ m :=
      dvd_trans (Finset.prod_dvd_prod_of_subset s m.primeFactors (fun p => p) hs)
        (Nat.prod_primeFactors_dvd m)
    exact ⟨⟨hdvd_s, hm.ne'⟩, hsf_s⟩

theorem primeFactors_prod_of_subset {m : ℕ} {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_pr : a.Prime := Nat.prime_of_mem_primeFactors (hs (mem_insert_self a t))
    have ht_sub : t ⊆ m.primeFactors := (subset_insert a t).trans hs
    rw [prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors (ht_sub hp)).ne_zero),
      ha_pr.primeFactors, ih ht_sub, ← insert_eq]

theorem moebius_prod_of_subset_primeFactors {m : ℕ} {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) :
    (moebius (∏ p ∈ s, p) : ℝ) = ∏ _p ∈ s, (-1 : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_pr : a.Prime := Nat.prime_of_mem_primeFactors (hs (mem_insert_self a t))
    have ht_sub : t ⊆ m.primeFactors := (subset_insert a t).trans hs
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (ht_sub hp)
      exact (Nat.coprime_primes ha_pr hp_pr).mpr fun heq => ha (heq ▸ hp)
    rw [prod_insert ha, prod_insert ha,
      isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul,
      moebius_apply_prime ha_pr, ih ht_sub]
    push_cast; rfl

theorem gcd_mul_of_coprime {a b L : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) L = Nat.gcd a L * Nat.gcd b L := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd (a * b) L ∣ a * Nat.gcd b L := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left L a))
    have h2 : Nat.gcd (a * b) L ∣ L * Nat.gcd b L :=
      (Nat.gcd_dvd_right _ _).trans (dvd_mul_right L (Nat.gcd b L))
    simpa only [Nat.gcd_mul_right] using Nat.dvd_gcd h1 h2
  · have hc' : Nat.Coprime (Nat.gcd a L) (Nat.gcd b L) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left a L)).coprime_dvd_right (Nat.gcd_dvd_left b L)
    exact hc'.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd ((Nat.gcd_dvd_left a L).trans (dvd_mul_right a b)) (Nat.gcd_dvd_right a L))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left b L).trans (dvd_mul_left b a)) (Nat.gcd_dvd_right b L))

theorem gcd_prod_of_subset_primeFactors {m L : ℕ} {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) :
    (Nat.gcd (∏ p ∈ s, p) L : ℝ) = ∏ p ∈ s, (Nat.gcd p L : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_pr : a.Prime := Nat.prime_of_mem_primeFactors (hs (mem_insert_self a t))
    have ht_sub : t ⊆ m.primeFactors := (subset_insert a t).trans hs
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (ht_sub hp)
      exact (Nat.coprime_primes ha_pr hp_pr).mpr fun heq => ha (heq ▸ hp)
    rw [prod_insert ha, prod_insert ha, gcd_mul_of_coprime hcop, Nat.cast_mul, ih ht_sub]

theorem totient_div_eq_prod_primeFactors {m : ℕ} (hm : 0 < m) :
    (m.totient : ℝ) / (m : ℝ) = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hprod_pos : (0 : ℝ) < ∏ p ∈ m.primeFactors, (p : ℝ) :=
    prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hnat := Nat.totient_mul_prod_primeFactors m
  have hreal : (m.totient : ℝ) * (∏ p ∈ m.primeFactors, (p : ℝ)) =
      (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have hcast : ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) =
        ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      rw [Nat.cast_prod]
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [← hcast, ← Nat.cast_prod, ← Nat.cast_mul, hnat, Nat.cast_mul]
  have hquot : (∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ m.primeFactors, ((p : ℝ) - 1)) / (∏ p ∈ m.primeFactors, (p : ℝ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp [hpR]
  rw [hquot, div_eq_div_iff hmR hprod_pos.ne']
  linarith [hreal]

/-- Exact radical totient-LCM identity for all `0 < m` and `0 < L`:
    `∑_{q₀ ∣ m, Squarefree q₀} μ(q₀) / lcm(q₀, L) = (φ(m) / (m * L))` if `Coprime m L`, else `0`. -/
theorem radical_lcm_mobius_sum {m L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    (∑ q₀ ∈ m.divisors.filter Squarefree, (moebius q₀ : ℝ) / (Nat.lcm q₀ L : ℝ)) =
      if Nat.Coprime m L then ((m.totient : ℝ) / (m : ℝ)) / (L : ℝ) else 0 := by
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hlcm_inv : ∀ q₀ ∈ m.divisors.filter Squarefree,
      (moebius q₀ : ℝ) / (Nat.lcm q₀ L : ℝ) =
        ((L : ℝ)⁻¹) * ((moebius q₀ : ℝ) * (Nat.gcd q₀ L : ℝ) / (q₀ : ℝ)) := by
    intro q₀ hq
    have hq_pos : 0 < q₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hq).1).1 hm
    have hqR : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hgl : (Nat.gcd q₀ L : ℝ) * (Nat.lcm q₀ L : ℝ) = (q₀ : ℝ) * (L : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm q₀ L
    have hlcm_pos : 0 < Nat.lcm q₀ L := Nat.lcm_pos hq_pos hL
    have hlR : (Nat.lcm q₀ L : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
    field_simp [hLR, hqR, hlR]
    linear_combination (moebius q₀ : ℝ) * hgl.symm
  rw [sum_congr rfl hlcm_inv, ← mul_sum, squarefree_divisors_eq_powerset_image hm,
    sum_image (fun s₁ hs₁ s₂ hs₂ h => by
      have hp1 := primeFactors_prod_of_subset (mem_powerset.mp hs₁)
      have hp2 := primeFactors_prod_of_subset (mem_powerset.mp hs₂)
      rw [← hp1, ← hp2, h])]
  have hpow_term : ∀ s ∈ m.primeFactors.powerset,
      (moebius (∏ p ∈ s, p) : ℝ) * (Nat.gcd (∏ p ∈ s, p) L : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) =
        ∏ p ∈ s, (-(Nat.gcd p L : ℝ) / (p : ℝ)) := by
    intro s hs
    have hsub := mem_powerset.mp hs
    rw [moebius_prod_of_subset_primeFactors hsub, gcd_prod_of_subset_primeFactors hsub,
      Nat.cast_prod, ← prod_mul_distrib, ← prod_div_distrib]
    exact prod_congr rfl fun p _ => by ring
  rw [sum_congr rfl hpow_term, sum_powerset_prod_one_add]
  by_cases hcop : Nat.Coprime m L
  · rw [if_pos hcop]
    have hpr_eq : (∏ p ∈ m.primeFactors, (1 + -(Nat.gcd p L : ℝ) / (p : ℝ))) =
        ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
      refine prod_congr rfl fun p hp => ?_
      have hcp : Nat.Coprime p L := hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      rw [hcp.gcd_eq_one, Nat.cast_one]
      ring
    rw [hpr_eq, ← totient_div_eq_prod_primeFactors hm]; ring
  · rw [if_neg hcop]
    have hgt1 : 1 < Nat.gcd m L := by
      have hpos : 0 < Nat.gcd m L := Nat.gcd_pos_of_pos_left L hm
      have hne1 : Nat.gcd m L ≠ 1 := hcop
      omega
    let p₀ := (Nat.gcd m L).minFac
    have hp₀_pr : p₀.Prime := Nat.minFac_prime hgt1.ne'
    have hp₀_dvd_g : p₀ ∣ Nat.gcd m L := Nat.minFac_dvd _
    have hp₀_mem : p₀ ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₀_pr, hp₀_dvd_g.trans (Nat.gcd_dvd_left m L), hm.ne'⟩
    have hp₀_gcd : Nat.gcd p₀ L = p₀ :=
      Nat.gcd_eq_left (hp₀_dvd_g.trans (Nat.gcd_dvd_right m L))
    have hp₀R : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀_pr.ne_zero
    have hzero : (∏ p ∈ m.primeFactors, (1 + -(Nat.gcd p L : ℝ) / (p : ℝ))) = 0 :=
      prod_eq_zero hp₀_mem (by rw [hp₀_gcd]; field_simp [hp₀R])
    rw [hzero, mul_zero]

theorem totient_div_eq_sum_moebius_div {m : ℕ} (hm : 0 < m) :
    (∑ q₀ ∈ m.divisors.filter Squarefree, (moebius q₀ : ℝ) / (q₀ : ℝ)) =
      (m.totient : ℝ) / (m : ℝ) := by
  have h := radical_lcm_mobius_sum hm zero_lt_one
  rw [if_pos (Nat.coprime_one_right m), Nat.cast_one, div_one] at h
  simpa only [Nat.lcm_one_right] using h

theorem sqfree_divisors_card_le_exceptional {m : ℕ} (hm : 0 < m) :
    (m.divisors.filter Squarefree).card ≤ (exceptional m).card := by
  refine card_le_card fun q₀ hq => ?_
  rw [squarefree_divisors_eq_powerset_image hm] at hq
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
  refine mem_image.mpr ⟨s, mem_powerset.mpr ((mem_powerset.mp hs).trans ?_), rfl⟩
  exact Nat.primeFactors_mono (dvd_mul_left m 2) (by omega)

theorem ratio_le_exceptional_card {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / (m.totient : ℝ) ≤ ((exceptional m).card : ℝ) := by
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hsub : insert 1 m.primeFactors ⊆ m.divisors.filter Squarefree := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hpx
    · exact mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.ne', squarefree_one⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hpx, hm.ne'⟩,
        (Nat.prime_of_mem_primeFactors hpx).squarefree⟩
  have h1_nmem : (1 : ℕ) ∉ m.primeFactors := fun h =>
    Nat.not_prime_one (Nat.prime_of_mem_primeFactors h)
  have hcard_le : m.primeFactors.card + 1 ≤ (exceptional m).card := by
    rw [← card_insert_of_not_mem h1_nmem]
    exact (card_le_card hsub).trans (sqfree_divisors_card_le_exceptional hm)
  have hrat : m ≤ (exceptional m).card * m.totient :=
    (BVArithmetic.ratio m).trans (Nat.mul_le_mul_right m.totient hcard_le)
  rw [div_le_iff₀ htot_pos]
  exact_mod_cast hrat

def Frad (m : ℕ) : ArithmeticFunction ℝ where
  toFun n := H1 m n * (moebius n : ℝ)
  map_zero' := by simp

theorem Frad_mult (m : ℕ) : IsMultiplicative (Frad m) := by
  constructor
  · simp [Frad, H1]
  intro a b hab
  dsimp [Frad, H1]
  rw [(IsMultiplicative.prodPrimeFactors (factor1 m)).map_mul_of_coprime hab,
    isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul]
  ring

theorem Frad_mul_H1 (m : ℕ) : Frad m * H1 m = (1 : ArithmeticFunction ℝ) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((Frad_mult m).mul (IsMultiplicative.prodPrimeFactors (factor1 m))) _
    isMultiplicative_one).mpr
  intro p i hp
  by_cases hi : i = 0
  · simp [hi, Frad, H1]
  have hn := pow_ne_zero i hp.ne_zero
  have hone : (1 : ArithmeticFunction ℝ) (p ^ i) = 0 :=
    one_apply_ne (by
      intro h1
      have := Nat.dvd_one.mp ⟨p ^ (i - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]; exact h1.symm⟩
      exact hp.ne_one this)
  rw [hone, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Frad m a * prodPrimeFactors (factor1 m) b),
    Nat.sum_divisors_prime_pow hp]
  have hsplit : range (i + 1) = insert 0 (insert 1 ((range (i + 1)).filter (fun k => 2 ≤ k))) := by
    ext k; simp only [mem_range, mem_insert, mem_filter]
    omega
  have h0_nmem : (0 : ℕ) ∉ insert 1 ((range (i + 1)).filter (fun k => 2 ≤ k)) := by simp
  have h1_nmem : (1 : ℕ) ∉ (range (i + 1)).filter (fun k => 2 ≤ k) := by simp
  rw [hsplit, sum_insert h0_nmem, sum_insert h1_nmem]
  have hhi_zero : ∀ k ∈ (range (i + 1)).filter (fun k => 2 ≤ k),
      Frad m (p ^ k) * prodPrimeFactors (factor1 m) (p ^ i / p ^ k) = 0 := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_filter.mp hk).2
    have hnsf : ¬ Squarefree (p ^ k) := by
      intro hsf
      have hdvd : p * p ∣ p ^ k := ⟨p ^ (k - 2), by
        calc p ^ k = p ^ (2 + (k - 2)) := by congr 1; omega
          _ = (p * p) * p ^ (k - 2) := by rw [pow_add, sq]⟩
      exact hp.not_unit (hsf p hdvd)
    dsimp [Frad]
    rw [moebius_eq_zero_of_not_squarefree hnsf, Int.cast_zero, mul_zero, zero_mul]
  rw [sum_eq_zero hhi_zero, add_zero]
  have hdiv1 : p ^ i / p = p ^ (i - 1) := by
    conv_lhs => rw [show p ^ i = p ^ (i - 1) * p by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    exact Nat.mul_div_cancel _ hp.pos
  have hF1 : Frad m 1 = 1 := by
    change prodPrimeFactors (factor1 m) 1 * (moebius 1 : ℝ) = 1
    rw [(IsMultiplicative.prodPrimeFactors (factor1 m)).map_one, moebius_apply_one]; norm_num
  have hFp : Frad m p = -prodPrimeFactors (factor1 m) p := by
    change H1 m p * (moebius p : ℝ) = -prodPrimeFactors (factor1 m) p
    rw [H1, moebius_apply_prime hp]; push_cast; ring
  simp only [pow_zero, Nat.div_one, pow_one, hdiv1, hF1, hFp, one_mul]
  by_cases hpm : p ∣ m
  · have hH_pi : prodPrimeFactors (factor1 m) (p ^ i) = 1 := by
      rw [prodPrimeFactors_apply hn, Nat.primeFactors_prime_pow hi hp, prod_singleton, factor1, if_pos hpm]
    have hH_p : prodPrimeFactors (factor1 m) p = 1 := by
      rw [prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton, factor1, if_pos hpm]
    have hH_sub : prodPrimeFactors (factor1 m) (p ^ (i - 1)) = 1 := by
      by_cases hi1 : i - 1 = 0
      · simp [hi1]
      · rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
          Nat.primeFactors_prime_pow hi1 hp, prod_singleton, factor1, if_pos hpm]
    rw [hH_pi, hH_p, hH_sub]; ring
  · have hH_pi : prodPrimeFactors (factor1 m) (p ^ i) = 0 := by
      rw [prodPrimeFactors_apply hn, Nat.primeFactors_prime_pow hi hp, prod_singleton, factor1, if_neg hpm]
    have hH_p : prodPrimeFactors (factor1 m) p = 0 := by
      rw [prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton, factor1, if_neg hpm]
    rw [hH_pi, hH_p]; ring

theorem Frad_eq_ite_sqfree_dvd {m q₀ : ℕ} (hm : 0 < m) (hq : 0 < q₀) :
    Frad m q₀ = if q₀ ∈ m.divisors.filter Squarefree then (moebius q₀ : ℝ) else 0 := by
  dsimp [Frad]
  rw [H1_apply_of_pos m hq]
  by_cases hsf : Squarefree q₀
  · by_cases hall : ∀ p ∈ q₀.primeFactors, p ∣ m
    · have hdvd : q₀ ∣ m := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf]
        have hsub : q₀.primeFactors ⊆ m.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp, hm.ne'⟩
        exact dvd_trans (Finset.prod_dvd_prod_of_subset q₀.primeFactors m.primeFactors (fun p => p) hsub)
          (Nat.prod_primeFactors_dvd m)
      rw [if_pos hall, if_pos (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hm.ne'⟩, hsf⟩), one_mul]
    · have hndvd : ¬ q₀ ∣ m := fun hdvd =>
        hall fun p hp => (Nat.dvd_of_mem_primeFactors hp).trans hdvd
      have hnmem : q₀ ∉ m.divisors.filter Squarefree := fun h =>
        hndvd (Nat.mem_divisors.mp (mem_filter.mp h).1).1
      rw [if_neg hall, if_neg hnmem, zero_mul]
  · have hnmem : q₀ ∉ m.divisors.filter Squarefree := fun h => hsf (mem_filter.mp h).2
    rw [if_neg hnmem, moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero, mul_zero]

/-- Quantitative truncation bound `|(∑_{d=1}^u H1 m d / d) - m / φ(m)|` for `0 < m` and `1 ≤ u ≤ X`. -/
theorem H1_inv_sum_approx {m u X : ℕ} (hm : 0 < m) (hu1 : 1 ≤ u) (huX : u ≤ X) :
    |(∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) - (m : ℝ) / (m.totient : ℝ)| ≤
      (((exceptional m).card : ℝ) ^ 3 * (1 + Real.log (X : ℝ))) / Real.sqrt (u : ℝ) := by
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu1
  have hsqu_pos : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.mpr hu_pos
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let Sq := m.divisors.filter Squarefree
  let B_prod := Sq ×ˢ Icc 1 u
  have hprod_eq : ((m.totient : ℝ) / (m : ℝ)) * (∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) =
      ∑ z ∈ B_prod, ((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ)) := by
    rw [← totient_div_eq_sum_moebius_div hm, sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product']
    exact sum_congr rfl fun z _ => by rw [div_mul_div_comm]
  have hsplit : (∑ z ∈ B_prod, ((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ))) =
      (∑ z ∈ B_prod.filter (fun z => z.1 * z.2 ≤ u),
        ((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ))) +
      (∑ z ∈ B_prod.filter (fun z => ¬ z.1 * z.2 ≤ u),
        ((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ))) :=
    (sum_filter_add_sum_filter_not B_prod (fun z => z.1 * z.2 ≤ u) _).symm
  -- 1. `z.1 * z.2 ≤ u` evaluates to `1` via `Frad_mul_H1` + `CoprimeKernel.exchange`
  have hle_eq_one :
      (∑ z ∈ B_prod.filter (fun z => z.1 * z.2 ≤ u),
        ((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ))) = 1 := by
    let U_tri := (Icc 1 u ×ˢ Icc 1 u).filter (fun z => z.1 * z.2 ≤ u)
    have hsub_tri : B_prod.filter (fun z => z.1 * z.2 ≤ u) ⊆ U_tri := by
      intro z hz
      obtain ⟨hzB, hprod⟩ := mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := mem_product.mp hzB
      have hq_pos : 1 ≤ z.1 :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hz1).1).1 hm
      have hd_pos : 1 ≤ z.2 := (mem_Icc.mp hz2).1
      have hq_le : z.1 ≤ u := (Nat.le_mul_of_pos_right z.1 hd_pos).trans hprod
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hq_pos, hq_le⟩, hz2⟩, hprod⟩
    have hterm_congr : ∀ z ∈ B_prod.filter (fun z => z.1 * z.2 ≤ u),
        ((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ)) =
          (Frad m z.1 / (z.1 : ℝ)) * (H1 m z.2 / (z.2 : ℝ)) := by
      intro z hz
      obtain ⟨hzB, _⟩ := mem_filter.mp hz
      obtain ⟨hz1, _⟩ := mem_product.mp hzB
      have hq_pos : 0 < z.1 :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hz1).1).1 hm
      rw [Frad_eq_ite_sqfree_dvd hm hq_pos, if_pos hz1, div_mul_div_comm]
    rw [sum_congr rfl hterm_congr]
    have hvan : ∀ z ∈ U_tri, z ∉ B_prod.filter (fun z => z.1 * z.2 ≤ u) →
        (Frad m z.1 / (z.1 : ℝ)) * (H1 m z.2 / (z.2 : ℝ)) = 0 := by
      intro z hz hnot
      obtain ⟨hzU, hprod⟩ := mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := mem_product.mp hzU
      have hnSq : z.1 ∉ Sq := fun hSq =>
        hnot (mem_filter.mpr ⟨mem_product.mpr ⟨hSq, hz2⟩, hprod⟩)
      rw [Frad_eq_ite_sqfree_dvd hm (mem_Icc.mp hz1).1, if_neg hnSq, zero_div, zero_mul]
    rw [sum_subset hsub_tri hvan]
    have hbij_tri :
        (∑ z ∈ U_tri, (Frad m z.1 / (z.1 : ℝ)) * (H1 m z.2 / (z.2 : ℝ))) =
          ∑ q₀ ∈ Icc 1 u, ∑ d ∈ Icc 1 (u / q₀), (Frad m q₀ / (q₀ : ℝ)) * (H1 m d / (d : ℝ)) := by
      symm
      rw [(sum_sigma (Icc 1 u) (fun q₀ => Icc 1 (u / q₀))
        (fun z => (Frad m z.1 / (z.1 : ℝ)) * (H1 m z.2 / (z.2 : ℝ)))).symm]
      refine sum_bij (fun z _ => (z.1, z.2)) ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨hq, hd⟩ := mem_sigma.mp hz
        obtain ⟨hq1, _⟩ := mem_Icc.mp hq
        obtain ⟨hd1, hdhi⟩ := mem_Icc.mp hd
        have hprod : z.1 * z.2 ≤ u := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq1).mp hdhi
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨hq, mem_Icc.mpr ⟨hd1, hdhi.trans (Nat.div_le_self u z.1)⟩⟩, hprod⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        dsimp at h1 h2; subst h1; subst h2; rfl
      · rintro ⟨q₀, d⟩ hz
        obtain ⟨hzU, hprod⟩ := mem_filter.mp hz
        obtain ⟨hq, hd⟩ := mem_product.mp hzU
        exact ⟨⟨q₀, d⟩, mem_sigma.mpr ⟨hq, mem_Icc.mpr
          ⟨(mem_Icc.mp hd).1, (Nat.le_div_iff_mul_le (mem_Icc.mp hq).1).mpr
            (by dsimp at hprod ⊢; rwa [mul_comm])⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij_tri,
      ← CoprimeKernel.exchange u (fun q₀ d => (Frad m q₀ / (q₀ : ℝ)) * (H1 m d / (d : ℝ)))]
    have hinner : ∀ n ∈ Icc 1 u,
        (∑ q₀ ∈ n.divisors, (Frad m q₀ / (q₀ : ℝ)) * (H1 m (n / q₀) / ((n / q₀ : ℕ) : ℝ))) =
          if n = 1 then 1 else 0 := by
      intro n _hn
      have heq_d : ∀ q₀ ∈ n.divisors,
          (Frad m q₀ / (q₀ : ℝ)) * (H1 m (n / q₀) / ((n / q₀ : ℕ) : ℝ)) =
            (Frad m q₀ * H1 m (n / q₀)) / (n : ℝ) := by
        intro q₀ hq
        rw [div_mul_div_comm, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1]
      rw [sum_congr rfl heq_d, ← sum_div]
      have hconv := congrArg (fun f : ArithmeticFunction ℝ => f n) (Frad_mul_H1 m)
      dsimp only at hconv
      rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun q₀ d => Frad m q₀ * H1 m d)] at hconv
      rw [hconv]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · rw [if_neg hn1, one_apply_ne hn1, zero_div]
    rw [sum_congr rfl hinner, sum_ite_eq', if_pos (mem_Icc.mpr ⟨le_rfl, hu1⟩)]
  -- 2. `u < z.1 * z.2` tail bounded by `((exceptional m).card)^2 * (1 + log X) / √u`
  have hgt_bd :
      |∑ z ∈ B_prod.filter (fun z => ¬ z.1 * z.2 ≤ u),
        ((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ))| ≤
      (((exceptional m).card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) / Real.sqrt (u : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper_z : ∀ z ∈ B_prod.filter (fun z => ¬ z.1 * z.2 ≤ u),
        |((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ))| ≤
          (H1 m z.2 / Real.sqrt (z.2 : ℝ)) / Real.sqrt (u : ℝ) := by
      intro z hz
      obtain ⟨hzB, hgt⟩ := mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := mem_product.mp hzB
      have hq1 : 1 ≤ z.1 :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hz1).1).1 hm
      have hd1 : 1 ≤ z.2 := (mem_Icc.mp hz2).1
      have hq_pos : (0 : ℝ) < z.1 := by exact_mod_cast hq1
      have hd_pos : (0 : ℝ) < z.2 := by exact_mod_cast hd1
      have hH_b := H1_bounds m hd1
      have hmu_le : |(moebius z.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hden_ge : Real.sqrt (u : ℝ) * Real.sqrt (z.2 : ℝ) ≤ (z.1 : ℝ) * (z.2 : ℝ) := by
        have hu_le_prod : (u : ℝ) ≤ (z.1 : ℝ) * (z.2 : ℝ) := by
          exact_mod_cast (not_le.mp hgt).le
        have hsq_le : Real.sqrt (u : ℝ) ≤ Real.sqrt (z.1 : ℝ) * Real.sqrt (z.2 : ℝ) :=
          (Real.sqrt_le_sqrt hu_le_prod).trans_eq (Real.sqrt_mul hq_pos.le _)
        have hsq_q : Real.sqrt (z.1 : ℝ) ≤ (z.1 : ℝ) := by
          have h1q : (1 : ℝ) ≤ z.1 := by exact_mod_cast hq1
          nlinarith [Real.mul_self_sqrt hq_pos.le, Real.sqrt_nonneg (z.1 : ℝ)]
        calc Real.sqrt (u : ℝ) * Real.sqrt (z.2 : ℝ)
            ≤ (Real.sqrt (z.1 : ℝ) * Real.sqrt (z.2 : ℝ)) * Real.sqrt (z.2 : ℝ) :=
              mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg _)
          _ = Real.sqrt (z.1 : ℝ) * (z.2 : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt hd_pos.le]
          _ ≤ (z.1 : ℝ) * (z.2 : ℝ) := mul_le_mul_of_nonneg_right hsq_q hd_pos.le
      rw [abs_div, abs_mul, abs_of_nonneg hH_b.1, abs_of_pos (mul_pos hq_pos hd_pos), div_div]
      exact div_le_div₀ hH_b.1 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmu_le hH_b.1)
        (mul_pos (Real.sqrt_pos.mpr hd_pos) hsqu_pos) (by rwa [mul_comm (Real.sqrt (z.2 : ℝ))])
    calc (∑ z ∈ B_prod.filter (fun z => ¬ z.1 * z.2 ≤ u),
            |((moebius z.1 : ℝ) * H1 m z.2) / ((z.1 : ℝ) * (z.2 : ℝ))|)
        ≤ ∑ z ∈ B_prod.filter (fun z => ¬ z.1 * z.2 ≤ u),
            (H1 m z.2 / Real.sqrt (z.2 : ℝ)) / Real.sqrt (u : ℝ) := sum_le_sum hper_z
      _ ≤ ∑ z ∈ B_prod, (H1 m z.2 / Real.sqrt (z.2 : ℝ)) / Real.sqrt (u : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ => by
            have hd1 := (mem_Icc.mp (mem_product.mp hz).2).1
            exact div_nonneg (div_nonneg (H1_bounds m hd1).1 (Real.sqrt_nonneg _)) hsqu_pos.le
      _ = ((Sq.card : ℝ) * ∑ d ∈ Icc 1 u, H1 m d / Real.sqrt (d : ℝ)) / Real.sqrt (u : ℝ) := by
          dsimp [B_prod]
          rw [← sum_div, sum_product]; simp only [sum_const, nsmul_eq_mul]
      _ ≤ (((exceptional m).card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) / Real.sqrt (u : ℝ) := by
          have hcard : (Sq.card : ℝ) ≤ ((exceptional m).card : ℝ) := by
            exact_mod_cast sqfree_divisors_card_le_exceptional hm
          refine div_le_div_of_nonneg_right ?_ hsqu_pos.le
          calc (Sq.card : ℝ) * (∑ d ∈ Icc 1 u, H1 m d / Real.sqrt (d : ℝ))
              ≤ ((exceptional m).card : ℝ) *
                  (((exceptional m).card : ℝ) * (1 + Real.log (X : ℝ))) :=
                mul_le_mul hcard (H1_sqrt_sum_le hm huX)
                  (sum_nonneg fun d hd => div_nonneg (H1_bounds m (mem_Icc.mp hd).1).1 (Real.sqrt_nonneg _))
                  (Nat.cast_nonneg _)
            _ = ((exceptional m).card : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) := by ring
  -- 3. Divide by `φ(m) / m` using `m / φ(m) ≤ (exceptional m).card`
  have hphi_err :
      |((m.totient : ℝ) / (m : ℝ)) * (∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) - 1| ≤
        (((exceptional m).card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) / Real.sqrt (u : ℝ) := by
    rw [hprod_eq, hsplit, hle_eq_one, add_sub_cancel_left]
    exact hgt_bd
  have hfactor :
      (∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) - (m : ℝ) / (m.totient : ℝ) =
        ((m : ℝ) / (m.totient : ℝ)) *
          (((m.totient : ℝ) / (m : ℝ)) * (∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) - 1) := by
    field_simp [hm_pos.ne', htot_pos.ne']; ring
  rw [hfactor, abs_mul, abs_of_pos (div_pos hm_pos htot_pos)]
  calc ((m : ℝ) / (m.totient : ℝ)) *
          |((m.totient : ℝ) / (m : ℝ)) * (∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) - 1|
      ≤ ((exceptional m).card : ℝ) *
          ((((exceptional m).card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) / Real.sqrt (u : ℝ)) :=
        mul_le_mul (ratio_le_exceptional_card hm) hphi_err (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (((exceptional m).card : ℝ) ^ 3 * (1 + Real.log (X : ℝ))) / Real.sqrt (u : ℝ) := by ring

theorem ordLog_trivial_bound {t X : ℕ} (ht : t ≤ X) (hl : 1 ≤ Real.log (X : ℝ)) :
    |ordLog t - 1| ≤ 3 * (Real.log (X : ℝ)) ^ 2 := by
  have hord_le : |ordLog t| ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by
    unfold ordLog
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ d ∈ Icc 1 t,
        |-(moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)| ≤ Real.log (X : ℝ) * (d : ℝ)⁻¹ := by
      intro d hd
      obtain ⟨hd1, hdt⟩ := mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlog_le : Real.log (d : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hd_pos (by exact_mod_cast hdt.trans ht)
      have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hlog_nn, abs_of_pos hd_pos, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc |(moebius d : ℝ)| * Real.log (d : ℝ) ≤ 1 * Real.log (X : ℝ) :=
            mul_le_mul hmu hlog_le hlog_nn zero_le_one
        _ = Real.log (X : ℝ) := one_mul _
    calc (∑ d ∈ Icc 1 t, |-(moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ)|)
        ≤ ∑ d ∈ Icc 1 t, Real.log (X : ℝ) * (d : ℝ)⁻¹ := sum_le_sum hper
      _ = Real.log (X : ℝ) * ∑ d ∈ Icc 1 t, (d : ℝ)⁻¹ := (mul_sum _ _ _).symm
      _ ≤ Real.log (X : ℝ) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (KernelMass.harmonic_le ht) (by linarith)
      _ ≤ 2 * (Real.log (X : ℝ)) ^ 2 := by nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  nlinarith

/-- Unconditional ZFC uniform asymptotic `logInv m u = m / φ(m) + O_{η, A}((log X)^{-(A + 2)})`
    across arbitrary small exponent `0 < η` and modulus `0 < m ≤ X^4`. -/
theorem logInv_uniform_any_eta {η A : ℝ} (hη : 0 < η) (ha : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℕ in atTop, ∀ m u : ℕ, 0 < m → m ≤ X ^ 4 →
      root X η ≤ u → u ≤ X →
      |logInv m u - (m : ℝ) / (m.totient : ℝ)| ≤ M / (Real.log (X : ℝ)) ^ (A + 2) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := ordinary_log_asymptotic (show 0 < A + 3 by linarith)
  obtain ⟨M₀, hM₀0, hM₀⟩ := plainInv_abs_sum_uniform_any_eta hη ha
  obtain ⟨C, hC0, hC⟩ := exceptional_scaled_pow4 hη
  refine ⟨2 * (C ^ 3 + 1) + (2 * K₁ * (2 / η) ^ (A + 3) + 6 * C) + M₀, by positivity, ?_⟩
  filter_upwards [
    fn_at_scale_any_eta (fun n => ordLog n - 1) hη (by linarith : 0 < A + 3) hK₁0 hK₁,
    hM₀,
    ranges ha,
    margin (A + 5) (η / 16) (by positivity),
    margin (A + 3) (13 * η / 32) (by positivity),
    eventually_ge_atTop 2] with X hs hplain hr hm16 hm32 hx m u hm hm' hu hu'
  have hl : 1 ≤ Real.log (X : ℝ) := hr.1
  have hp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hg : 0 < Real.log (X : ℝ) := by linarith
  have hu1 : 1 ≤ u := by
    have h1 : (1 : ℝ) ≤ root X η := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) hη.le
    exact_mod_cast h1.trans hu
  rw [logInv_transfer]
  have hdecomp :
      ((∑ d ∈ Icc 1 u, (H1 m d / (d : ℝ)) * ordLog (u / d)) -
        (∑ d ∈ Icc 1 u, (H1 m d * Real.log (d : ℝ) / (d : ℝ)) * CoprimeKernel.ordinary (u / d))) -
        (m : ℝ) / (m.totient : ℝ) =
      ((∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) - (m : ℝ) / (m.totient : ℝ)) +
      (∑ d ∈ Icc 1 u, (H1 m d / (d : ℝ)) * (ordLog (u / d) - 1)) -
      (∑ d ∈ Icc 1 u, (H1 m d * Real.log (d : ℝ) / (d : ℝ)) * CoprimeKernel.ordinary (u / d)) := by
    have h1 : (∑ d ∈ Icc 1 u, (H1 m d / (d : ℝ)) * ordLog (u / d)) =
        (∑ d ∈ Icc 1 u, H1 m d / (d : ℝ)) +
        (∑ d ∈ Icc 1 u, (H1 m d / (d : ℝ)) * (ordLog (u / d) - 1)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    rw [h1]; ring
  rw [hdecomp, add_div, add_div]
  refine ((abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans ?_
  refine add_le_add (add_le_add ?_ ?_) ?_
  -- Piece 1: `|(∑ H1 m d / d) - m / φ(m)|`
  · refine (H1_inv_sum_approx hm hu1 hu').trans ?_
    have hcard := hC X m hx hm hm'
    have hsqu_ge : root X (η / 2) ≤ Real.sqrt (u : ℝ) := by
      have : Real.sqrt (root X η) ≤ Real.sqrt (u : ℝ) := Real.sqrt_le_sqrt hu
      refine le_trans ?_ this
      unfold root
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; exact le_of_eq (by congr 1; ring)
    have hcard3 : ((exceptional m).card : ℝ) ^ 3 ≤ (C ^ 3 + 1) * root X (3 * η / 32) := by
      have hc3 : ((exceptional m).card : ℝ) ^ 3 ≤ (C * root X (η / 32)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3
      refine hc3.trans ?_
      rw [mul_pow]
      have hrp3 : (root X (η / 32)) ^ 3 = root X (3 * η / 32) := by
        unfold root; rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
      rw [hrp3]
      exact mul_le_mul_of_nonneg_right (by linarith) (by unfold root; positivity)
    have hr_pos : 0 < root X (13 * η / 32) := by unfold root; positivity
    have hr3_pos : 0 < root X (3 * η / 32) := by unfold root; positivity
    have hr_split : root X (η / 2) = root X (3 * η / 32) * root X (13 * η / 32) := by
      unfold root; rw [← Real.rpow_add hp]; congr 1; ring
    have h1L : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
    calc (((exceptional m).card : ℝ) ^ 3 * (1 + Real.log (X : ℝ))) / Real.sqrt (u : ℝ)
        ≤ (((C ^ 3 + 1) * root X (3 * η / 32)) * (2 * Real.log (X : ℝ))) /
            (root X (3 * η / 32) * root X (13 * η / 32)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hcard3 h1L (by positivity) (by positivity))
            (by positivity) (hr_split.symm.le.trans hsqu_ge)
      _ = 2 * (C ^ 3 + 1) * Real.log (X : ℝ) / root X (13 * η / 32) := by
          field_simp [hr3_pos.ne', hr_pos.ne']; ring
      _ ≤ 2 * (C ^ 3 + 1) / (Real.log (X : ℝ)) ^ (A + 2) := by
          rw [div_le_div_iff₀ hr_pos (by positivity), mul_assoc]
          have hpow : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2) =
              (Real.log (X : ℝ)) ^ (A + 3) := by
            rw [show A + 3 = (A + 2) + 1 by ring, Real.rpow_add_one hg.ne' (A + 2), mul_comm]
          rw [hpow]
          have hC3_nn : 0 ≤ 2 * (C ^ 3 + 1) := by positivity
          have hmul32 := mul_le_mul_of_nonneg_left hm32 hC3_nn
          have hcr_nn : 0 ≤ 2 * (C ^ 3 + 1) * root X (13 * η / 32) :=
            mul_nonneg hC3_nn hr_pos.le
          linarith only [hmul32, hcr_nn]
  -- Piece 2: `|∑ (H1 m d / d) * (ordLog (u / d) - 1)|`
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    let D : ℝ := root X (η / 4)
    have hD : 0 < D := by unfold D root; positivity
    have hsqD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
    let ε : ℝ := K₁ * (2 / η) ^ (A + 3) / (Real.log (X : ℝ)) ^ (A + 3)
    have hε : 0 ≤ ε := by unfold ε; positivity
    have hsplit_d : ∀ d ∈ Icc 1 u,
        |(H1 m d / (d : ℝ)) * (ordLog (u / d) - 1)| ≤
          ε * (d : ℝ)⁻¹ +
            (H1 m d / Real.sqrt (d : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2 / Real.sqrt D) := by
      intro d hd
      have hd1 := (mem_Icc.mp hd).1
      have hH_b := H1_bounds m hd1
      have hH_nn : 0 ≤ H1 m d := hH_b.1
      rcases le_total (d : ℝ) D with hh | hh
      · refine le_add_of_le_of_nonneg ?_
          (mul_nonneg (div_nonneg hH_nn (Real.sqrt_nonneg _)) (div_nonneg (by positivity) hsqD_pos.le))
        rw [abs_mul, abs_div, abs_of_nonneg hH_b.1, abs_of_nonneg (Nat.cast_nonneg d), mul_comm ε]
        exact mul_le_mul (by rw [← one_div]; exact div_le_div_of_nonneg_right hH_b.2 (Nat.cast_nonneg d))
          (hs u d hu hd1 hh) (abs_nonneg _) (by positivity)
      · refine le_add_of_nonneg_of_le (mul_nonneg hε (by positivity)) ?_
        have htr := ordLog_trivial_bound ((Nat.div_le_self u d).trans hu') hl
        have hsq_le := Real.sqrt_le_sqrt hh
        rw [abs_mul, abs_div, abs_of_nonneg hH_b.1, abs_of_nonneg (Nat.cast_nonneg d)]
        calc (H1 m d / (d : ℝ)) * |ordLog (u / d) - 1|
            ≤ (H1 m d / (d : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left htr (div_nonneg hH_b.1 (Nat.cast_nonneg d))
          _ ≤ (H1 m d / (d : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2) * (Real.sqrt (d : ℝ) / Real.sqrt D) :=
              le_mul_of_one_le_right
                (mul_nonneg (div_nonneg hH_nn (Nat.cast_nonneg d)) (by positivity))
                ((one_le_div hsqD_pos).mpr hsq_le)
          _ = (H1 m d / Real.sqrt (d : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2 / Real.sqrt D) := by
              have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
              have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
              have hsq_d : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
                Real.mul_self_sqrt hd_pos.le
              rw [div_mul_eq_mul_div, div_mul_div_comm, div_mul_div_comm,
                div_eq_div_iff (mul_ne_zero hd_pos.ne' hsqD_pos.ne')
                  (mul_ne_zero hs_pos.ne' hsqD_pos.ne')]
              linear_combination (H1 m d * (3 * (Real.log (X : ℝ)) ^ 2) * Real.sqrt D) * hsq_d
    refine (sum_le_sum hsplit_d).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_mul]
    conv_rhs => rw [add_div]
    refine add_le_add ?_ ?_
    · have hharm := mul_le_mul_of_nonneg_left (KernelMass.harmonic_le hu') hε
      refine hharm.trans ?_
      have h12 : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
      refine (mul_le_mul_of_nonneg_left h12 hε).trans ?_
      dsimp [ε]
      have he : (Real.log (X : ℝ)) ^ (A + 3) = (Real.log (X : ℝ)) ^ (A + 2) * Real.log (X : ℝ) := by
        rw [← Real.rpow_add_one hg.ne' (A + 2)]; congr 1; ring
      rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact le_of_eq (by ring)
    · have hH_sum := mul_le_mul_of_nonneg_right (H1_sqrt_sum_le hm hu')
        (show 0 ≤ 3 * (Real.log (X : ℝ)) ^ 2 / Real.sqrt D by positivity)
      refine hH_sum.trans ?_
      have hsqrtD : Real.sqrt D = root X (η / 32) * root X (η / 32) * root X (η / 16) := by
        dsimp [D]; unfold root
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
        congr 1; ring
      have hcard := hC X m hx hm hm'
      have hr32_pos : 0 < root X (η / 32) := by unfold root; positivity
      have hr16_pos : 0 < root X (η / 16) := by unfold root; positivity
      have hr32_ge1 : 1 ≤ root X (η / 32) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
      have h1L3 : (1 + Real.log (X : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2) ≤
          6 * (Real.log (X : ℝ)) ^ 3 := by nlinarith
      have hstep1 : ((exceptional m).card : ℝ) * (1 + Real.log (X : ℝ)) *
          (3 * (Real.log (X : ℝ)) ^ 2 / Real.sqrt D) ≤
          6 * C * (Real.log (X : ℝ)) ^ 3 / root X (η / 16) := by
        rw [mul_div_assoc', mul_assoc ((exceptional m).card : ℝ), hsqrtD]
        have hden_ge : root X (η / 32) * 1 * root X (η / 16) ≤
            root X (η / 32) * root X (η / 32) * root X (η / 16) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr32_ge1 hr32_pos.le) hr16_pos.le
        have hnum_le : ((exceptional m).card : ℝ) *
            ((1 + Real.log (X : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2)) ≤
            (C * root X (η / 32)) * (6 * (Real.log (X : ℝ)) ^ 3) :=
          mul_le_mul hcard h1L3 (by positivity) (by positivity)
        calc ((exceptional m).card : ℝ) *
                ((1 + Real.log (X : ℝ)) * (3 * (Real.log (X : ℝ)) ^ 2)) /
                (root X (η / 32) * root X (η / 32) * root X (η / 16))
            ≤ (C * root X (η / 32)) * (6 * (Real.log (X : ℝ)) ^ 3) /
                (root X (η / 32) * 1 * root X (η / 16)) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = 6 * C * (Real.log (X : ℝ)) ^ 3 / root X (η / 16) := by
              field_simp [hr32_pos.ne', hr16_pos.ne']; ring
      have hstep1' : ((exceptional m).card : ℝ) * (1 + Real.log (X : ℝ)) *
          (3 * (Real.log (X : ℝ)) ^ 2 / Real.sqrt D) ≤
          6 * C / (Real.log (X : ℝ)) ^ (A + 2) := by
        refine hstep1.trans ?_
        have hpow_add : (Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ (A + 2) =
            (Real.log (X : ℝ)) ^ (A + 5) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 3, ← Real.rpow_add hg]
          congr 1; push_cast; ring
        rw [div_le_div_iff₀ hr16_pos (by positivity), mul_assoc, hpow_add]
        have hmul16 := mul_le_mul_of_nonneg_left hm16 hC0
        have hcr_nn : 0 ≤ C * root X (η / 16) := mul_nonneg hC0 hr16_pos.le
        linarith only [hmul16, hcr_nn]
      exact hstep1'
  -- Piece 3: `|∑ (H1 m d * log d / d) * ordinary (u / d)| ≤ log X * (M₀ / (log X)^(A + 3))`
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have hlog_pull : ∀ d ∈ Icc 1 u,
        |(H1 m d * Real.log (d : ℝ) / (d : ℝ)) * CoprimeKernel.ordinary (u / d)| ≤
          Real.log (X : ℝ) * |(H1 m d / (d : ℝ)) * CoprimeKernel.ordinary (u / d)| := by
      intro d hd
      obtain ⟨hd1, hdu⟩ := mem_Icc.mp hd
      have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlog_le : Real.log (d : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdu.trans hu')
      have hrew_d : (H1 m d * Real.log (d : ℝ) / (d : ℝ)) * CoprimeKernel.ordinary (u / d) =
          Real.log (d : ℝ) * ((H1 m d / (d : ℝ)) * CoprimeKernel.ordinary (u / d)) := by ring
      rw [hrew_d, abs_mul, abs_of_nonneg hlog_nn]
      exact mul_le_mul_of_nonneg_right hlog_le (abs_nonneg _)
    calc (∑ d ∈ Icc 1 u, |(H1 m d * Real.log (d : ℝ) / (d : ℝ)) * CoprimeKernel.ordinary (u / d)|)
        ≤ ∑ d ∈ Icc 1 u, Real.log (X : ℝ) *
            |(H1 m d / (d : ℝ)) * CoprimeKernel.ordinary (u / d)| := sum_le_sum hlog_pull
      _ = Real.log (X : ℝ) *
            ∑ d ∈ Icc 1 u, |(H1 m d / (d : ℝ)) * CoprimeKernel.ordinary (u / d)| :=
          (mul_sum _ _ _).symm
      _ ≤ Real.log (X : ℝ) * (M₀ / (Real.log (X : ℝ)) ^ (A + 3)) :=
          mul_le_mul_of_nonneg_left (hplain m u hm hm' hu hu') hg.le
      _ = M₀ / (Real.log (X : ℝ)) ^ (A + 2) := by
          have he : (Real.log (X : ℝ)) ^ (A + 3) =
              (Real.log (X : ℝ)) ^ (A + 2) * Real.log (X : ℝ) := by
            rw [← Real.rpow_add_one hg.ne' (A + 2)]; congr 1; ring
          rw [he]; field_simp [hg.ne', (Real.rpow_pos_of_pos hg (A + 2)).ne']; ring

end

#print axioms K_UVY_eq_K_UV
#print axioms K_UVY_universal_zero_cone
#print axioms K_UVY_roughness_free_skew_dichotomy
#print axioms K_UVY_polynomial_super_zero_cone
#print axioms K_UVY_power_profile_super_zero_cone
#print axioms K_UVY_power_profile_super_zero_cone_sharp
#print axioms K_UVY_u_rough_split
#print axioms K_UVY_rough_triprime_dichotomy
#print axioms K_UVY_two_super_Y_triprime_neg
#print axioms presieve_sos_rank_barrier
#print axioms crt_dual_phase_split
#print axioms continuum_semiprime_quarter_mass_integral
#print axioms continuum_rough_semiprime_neg_mass_integral
#print axioms sub_presieve_decoupled_skew_integral
#print axioms continuum_zero_limit_M2_and_collision_product
#print axioms ordinary_log_asymptotic
#print axioms plainInv_uniform_any_eta
#print axioms radical_lcm_mobius_sum
#print axioms H1_inv_sum_approx
#print axioms logInv_uniform_any_eta
end GoldbachZfcReduction.Paper7KernelContinuum
