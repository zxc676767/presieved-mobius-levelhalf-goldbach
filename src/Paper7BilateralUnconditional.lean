import Paper7BilateralPeel

/- Paper 7, Theorem 1.4 (`thm:presieved`), Clause (vii) — Prime-Fiber Divisibility Correlation Jump
   and Complete Axiom Audit of Bilateral Premiseless ZFC Reductions:
   - `primeFiberCorr`, `presieve_prime_mul_eq`, `low_prime_mul_split`, `muTypeI_prime_mul_split`
   - `invCop_moebius_sum_bound`, `sieved_low_coprime_approx`, `sieved_moebius_coprime_bound`,
     `sieved_muTypeI_coprime_bound`, `fiber_high_sqfactor_tail`
   - `prime_fiber_common_factorization` and `prime_fiber_divisibility_jump_unconditional`
   - `#print axioms` verification for all exported theorems of Step 2B -/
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

/- ### 6. Prime-Fiber Divisibility Correlation Jump across `p = Y_δ` -/

/-- Prime-fiber divisibility correlation `D_{f_R}(p)` (`Paper 7`, Theorem 1.4(vii), line 202). -/
def primeFiberCorr (X T U V Y : ℕ) (ρ : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ m ∈ (Icc 2 (X - 1)).filter
      (fun m => p ∣ m ∧ Nat.Coprime m X ∧ Squarefree m ∧ 2 ≤ m.primeFactors.card),
    boundedSqPresieve T ρ m * K_UVY U V Y m

def fiberRho (p T : ℕ) (ρ : ℕ → ℝ) (v : ℕ) : ℝ :=
  if ¬ Nat.Coprime v p then 0 else ρ v + (if p * v ≤ T then ρ (p * v) else 0)

theorem fiberRho_not_squarefree {p T : ℕ} {ρ : ℕ → ℝ}
    (hρ_sf : ∀ u, ¬ Squarefree u → ρ u = 0) {v : ℕ} (hnsf : ¬ Squarefree v) :
    fiberRho p T ρ v = 0 := by
  unfold fiberRho
  by_cases hnc : ¬ Nat.Coprime v p
  · rw [if_pos hnc]
  · rw [if_neg hnc]
    by_cases hpv : p * v ≤ T
    · have hnsf_pv : ¬ Squarefree (p * v) :=
        fun hsf => hnsf (hsf.squarefree_of_dvd (dvd_mul_left v p))
      rw [if_pos hpv, hρ_sf v hnsf, hρ_sf (p * v) hnsf_pv, add_zero]
    · rw [if_neg hpv, add_zero, hρ_sf v hnsf]

theorem fiberRho_abs_le {p T : ℕ} {ρ : ℕ → ℝ} (hp : p.Prime)
    (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1) :
    ∀ v ∈ Icc 1 T, |fiberRho p T ρ v| ≤ 2 := by
  intro v hv
  unfold fiberRho
  by_cases hnc : ¬ Nat.Coprime v p
  · rw [if_pos hnc, abs_zero]; norm_num
  · rw [if_neg hnc]
    by_cases hpv : p * v ≤ T
    · rw [if_pos hpv]
      have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
      have hpvI : p * v ∈ Icc 1 T := mem_Icc.mpr ⟨Nat.mul_pos hp.pos hv1, hpv⟩
      exact (abs_add_le _ _).trans ((add_le_add (hρ_bd v hv) (hρ_bd (p * v) hpvI)).trans_eq (by norm_num))
    · rw [if_neg hpv, add_zero]; exact (hρ_bd v hv).trans one_le_two

theorem fiberRho_one_of_gt {p T : ℕ} {ρ : ℕ → ℝ}
    (hρ1 : ρ 1 = 1) (hp : p.Prime) (hTp : T < p) :
    fiberRho p T ρ 1 = 1 := by
  unfold fiberRho
  have hc : Nat.Coprime 1 p := Nat.coprime_one_left p
  have hnot : ¬ (p * 1 ≤ T) := by have := hp.pos; omega
  rw [if_neg (not_not.mpr hc), if_neg hnot, hρ1, add_zero]

theorem selbergLambda_one_sq {T : ℕ} (hT1 : 1 ≤ T) (ρ' : ℕ → ℝ) :
    selbergLambda T ρ' 1 = (ρ' 1) ^ 2 := by
  unfold selbergLambda
  have hset : (Icc 1 T ×ˢ Icc 1 T).filter (fun z => Nat.lcm z.1 z.2 = 1) = {(1, 1)} := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hl⟩
      exact ⟨Nat.eq_one_of_dvd_one (hl ▸ Nat.dvd_lcm_left a b),
             Nat.eq_one_of_dvd_one (hl ▸ Nat.dvd_lcm_right a b)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨le_rfl, hT1⟩, ⟨le_rfl, hT1⟩⟩, Nat.lcm_one_left 1⟩
  rw [hset, sum_singleton, sq]

theorem presieve_prime_mul_eq {p T m' : ℕ} (hp : p.Prime) (hm' : 1 ≤ m')
    (hcop : Nat.Coprime m' p) (ρ : ℕ → ℝ) :
    boundedSqPresieve T ρ (p * m') = boundedSqPresieve T (fiberRho p T ρ) m' := by
  unfold boundedSqPresieve
  congr 1
  let D_pm := (p * m').divisors.filter (fun u => u ≤ T)
  have hsplit : (∑ u ∈ D_pm, ρ u) =
      (∑ u ∈ D_pm.filter (fun u => ¬ (p ∣ u)), ρ u) +
      (∑ u ∈ D_pm.filter (fun u => p ∣ u), ρ u) := by
    simp only [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by by_cases h : p ∣ u <;> simp [h]
  rw [hsplit]
  have hno_p : D_pm.filter (fun u => ¬ (p ∣ u)) = m'.divisors.filter (fun v => v ≤ T) := by
    ext u
    simp only [D_pm, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hdvd, _⟩, huT⟩, hnp⟩
      exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left hdvd, by omega⟩, huT⟩
    · rintro ⟨⟨hdvd, _⟩, huT⟩
      have hnp : ¬ (p ∣ u) := fun hpu =>
        hp.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hpu hdvd) (dvd_refl p)))
      exact ⟨⟨⟨dvd_mul_of_dvd_right hdvd p, (Nat.mul_pos hp.pos hm').ne'⟩, huT⟩, hnp⟩
  have hyes_p : (∑ u ∈ D_pm.filter (fun u => p ∣ u), ρ u) =
      ∑ v ∈ m'.divisors.filter (fun v => v ≤ T), if p * v ≤ T then ρ (p * v) else 0 := by
    rw [← sum_filter]
    have hfilt_eq : (m'.divisors.filter (fun v => v ≤ T)).filter (fun v => p * v ≤ T) =
        m'.divisors.filter (fun v => p * v ≤ T) := by
      ext v; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
             fun h => ⟨⟨h.1, (Nat.le_mul_of_pos_left v hp.pos).trans h.2⟩, h.2⟩⟩
    rw [hfilt_eq]
    symm
    refine sum_bij' (fun v _ => p * v) (fun u _ => u / p) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hd, hpvT⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hd).1, (Nat.mul_pos hp.pos hm').ne'⟩, hpvT⟩,
        dvd_mul_right p v⟩
    · intro u hu
      obtain ⟨hdu, hpu⟩ := mem_filter.mp hu
      obtain ⟨hdpm, huT⟩ := mem_filter.mp hdu
      have hmul : p * (u / p) = u := Nat.mul_div_cancel' hpu
      have hdvd_m' : u / p ∣ m' :=
        (Nat.mul_dvd_mul_iff_left hp.pos).mp (hmul.symm ▸ (Nat.mem_divisors.mp hdpm).1)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_m', by omega⟩, hmul.symm ▸ huT⟩
    · intro v _; exact Nat.mul_div_right v hp.pos
    · intro u hu; exact Nat.mul_div_cancel' (mem_filter.mp hu).2
    · intro _ _; rfl
  rw [hno_p, hyes_p, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have hvc : Nat.Coprime v p := hcop.coprime_dvd_left (Nat.mem_divisors.mp (mem_filter.mp hv).1).1
  unfold fiberRho
  rw [if_neg (not_not.mpr hvc)]

theorem low_prime_mul_split {p Y m' : ℕ} (hp : p.Prime) (hcop : Nat.Coprime m' p) :
    WeightedPan.low (p * m') Y =
      WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
        Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0 := by
  unfold WeightedPan.low
  have hsplit : (∑ d₀ ∈ Icc 2 Y, if d₀ ∣ p * m' then weight d₀ else 0) =
      (∑ d₀ ∈ (Icc 2 Y).filter (fun d₀ => ¬ (p ∣ d₀)), if d₀ ∣ p * m' then weight d₀ else 0) +
      (∑ d₀ ∈ (Icc 2 Y).filter (fun d₀ => p ∣ d₀), if d₀ ∣ p * m' then weight d₀ else 0) := by
    simp only [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun d₀ _ => by by_cases h : p ∣ d₀ <;> simp [h]
  rw [hsplit]
  have h1 : (∑ d₀ ∈ (Icc 2 Y).filter (fun d₀ => ¬ (p ∣ d₀)), if d₀ ∣ p * m' then weight d₀ else 0) =
      ∑ d₀ ∈ Icc 2 Y, if d₀ ∣ m' then weight d₀ else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun d₀ _ => ?_
    by_cases hpd : p ∣ d₀
    · have hnd : ¬ (d₀ ∣ m') := fun hdm =>
        hp.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hpd hdm) (dvd_refl p)))
      simp [hpd, hnd]
    · have hiff : d₀ ∣ p * m' ↔ d₀ ∣ m' :=
        ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h p⟩
      simp [hpd, hiff]
  have h2 : (∑ d₀ ∈ (Icc 2 Y).filter (fun d₀ => p ∣ d₀), if d₀ ∣ p * m' then weight d₀ else 0) =
      ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then weight (p * d₁) else 0 := by
    symm
    refine sum_bij' (fun d₁ _ => p * d₁) (fun d₀ _ => d₀ / p) ?_ ?_ ?_ ?_ ?_
    · intro d₁ hd₁; dsimp only
      obtain ⟨hd1, hdYp⟩ := mem_Icc.mp hd₁
      have hp2 := hp.two_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,
        (Nat.mul_le_mul_left p hdYp).trans (Nat.mul_div_le Y p)⟩, dvd_mul_right p d₁⟩
    · intro d₀ hd₀; dsimp only
      obtain ⟨hdI, hpd⟩ := mem_filter.mp hd₀
      obtain ⟨hd2, hdY⟩ := mem_Icc.mp hdI
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos,
        Nat.div_le_div_right hdY⟩
    · intro d₁ _; exact Nat.mul_div_right d₁ hp.pos
    · intro d₀ hd₀; exact Nat.mul_div_cancel' (mem_filter.mp hd₀).2
    · intro d₁ _
      simp only [Nat.mul_dvd_mul_iff_left hp.pos]
  have h3 : (∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then weight (p * d₁) else 0) =
      Real.log (p : ℝ) * (∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) -
        ∑ d₁ ∈ Icc 2 (Y / p), if d₁ ∣ m' then weight d₁ else 0 := by
    have hpt : ∀ d₁ ∈ Icc 1 (Y / p),
        (if d₁ ∣ m' then weight (p * d₁) else 0) =
        Real.log (p : ℝ) * (if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) -
          (if d₁ ∣ m' then weight d₁ else 0) := by
      intro d₁ hd₁
      have hd1 : 1 ≤ d₁ := (mem_Icc.mp hd₁).1
      by_cases hdm : d₁ ∣ m'
      · rw [if_pos hdm, if_pos hdm, if_pos hdm]
        have hcp : Nat.Coprime p d₁ := hcop.symm.coprime_dvd_right hdm
        unfold weight
        rw [isMultiplicative_moebius.map_mul_of_coprime hcp, Int.cast_mul,
          moebius_apply_prime hp, Int.cast_neg, Int.cast_one, Nat.cast_mul,
          Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast (show d₁ ≠ 0 by omega))]
        ring
      · simp [hdm]
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum]
    congr 1
    symm
    apply sum_subset (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    intro d₁ hd hnot
    rw [mem_Icc] at hd hnot
    rw [show d₁ = 1 by omega, weight_one]; split_ifs <;> rfl
  rw [h1, h2, h3]; ring

theorem muTypeI_eq_neg_rect_sum (U V : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    muTypeI U V n =
      -∑ z ∈ (Icc 1 U ×ˢ Icc 1 V).filter (fun z => z.1 * z.2 ∣ n),
        (moebius z.1 : ℝ) * (moebius z.2 : ℝ) := by
  unfold muTypeI
  congr 1
  calc (∑ d ∈ n.divisors.filter (fun d => d ≤ U * V), gammaUV U V d)
      = ∑ w ∈ (n.divisors.filter (fun d => d ≤ U * V)).sigma Nat.divisorsAntidiagonal,
          smallMu U w.2.1 * smallMu V w.2.2 := by
        simp_rw [gammaUV_apply]
        exact (sum_sigma (s := n.divisors.filter (fun d => d ≤ U * V))
          (t := Nat.divisorsAntidiagonal) (f := fun w => smallMu U w.2.1 * smallMu V w.2.2)).symm
    _ = ∑ w ∈ ((n.divisors.filter (fun d => d ≤ U * V)).sigma Nat.divisorsAntidiagonal).filter
          (fun w => w.2.1 ≤ U ∧ w.2.2 ≤ V),
          (moebius w.2.1 : ℝ) * (moebius w.2.2 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun w _ => ?_
        unfold smallMu
        rw [VaughanIdentity.low_apply, VaughanIdentity.low_apply, intCoe_apply]
        by_cases h1 : w.2.1 ≤ U <;> by_cases h2 : w.2.2 ≤ V <;> simp [h1, h2]
    _ = ∑ z ∈ (Icc 1 U ×ˢ Icc 1 V).filter (fun z => z.1 * z.2 ∣ n),
          (moebius z.1 : ℝ) * (moebius z.2 : ℝ) := by
        refine sum_bij' (fun w _ => w.2) (fun z _ => ⟨z.1 * z.2, z⟩) ?_ ?_ ?_ ?_ ?_
        · intro w hw
          obtain ⟨hw_sig, h1, h2⟩ := mem_filter.mp hw
          obtain ⟨hd_filt, hanti⟩ := mem_sigma.mp hw_sig
          obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hanti
          have hd_pos := Nat.pos_of_ne_zero hne
          exact mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (hmul.symm ▸ hd_pos), h1⟩,
             mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul.symm ▸ hd_pos), h2⟩⟩,
            hmul.symm ▸ (Nat.mem_divisors.mp (mem_filter.mp hd_filt).1).1⟩
        · intro z hz
          obtain ⟨hp, hdvd⟩ := mem_filter.mp hz
          obtain ⟨ha, hb⟩ := mem_product.mp hp
          obtain ⟨ha1, haU⟩ := mem_Icc.mp ha
          obtain ⟨hb1, hbV⟩ := mem_Icc.mp hb
          exact mem_filter.mpr ⟨mem_sigma.mpr
            ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, Nat.mul_le_mul haU hbV⟩,
             Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos ha1 hb1).ne'⟩⟩, haU, hbV⟩
        · rintro ⟨d, z⟩ hw
          have hmul := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp (mem_filter.mp hw).1).2).1
          exact Sigma.ext hmul HEq.rfl
        · intro _ _; rfl
        · intro _ _; rfl

theorem muTypeI_prime_mul_split {p U V m' : ℕ} (hp : p.Prime) (hUp : U < p)
    (hm' : 1 ≤ m') (hcop : Nat.Coprime m' p) :
    muTypeI U V (p * m') = muTypeI U V m' - muTypeI U (V / p) m' := by
  rw [muTypeI_eq_neg_rect_sum U V (Nat.mul_pos hp.pos hm'),
    muTypeI_eq_neg_rect_sum U V hm', muTypeI_eq_neg_rect_sum U (V / p) hm']
  let S_pm := (Icc 1 U ×ˢ Icc 1 V).filter (fun z => z.1 * z.2 ∣ p * m')
  have hsplit : (∑ z ∈ S_pm, (moebius z.1 : ℝ) * (moebius z.2 : ℝ)) =
      (∑ z ∈ S_pm.filter (fun z => ¬ (p ∣ z.2)), (moebius z.1 : ℝ) * (moebius z.2 : ℝ)) +
      (∑ z ∈ S_pm.filter (fun z => p ∣ z.2), (moebius z.1 : ℝ) * (moebius z.2 : ℝ)) := by
    simp only [sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => by by_cases h : p ∣ z.2 <;> simp [h]
  have hno : S_pm.filter (fun z => ¬ (p ∣ z.2)) =
      (Icc 1 U ×ˢ Icc 1 V).filter (fun z => z.1 * z.2 ∣ m') := by
    ext ⟨a, b⟩
    simp only [S_pm, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨ha1, haU⟩, hb⟩, hdvd⟩, hnpb⟩
      have hcpa : Nat.Coprime p a :=
        hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 (lt_of_le_of_lt haU hUp))
      have hcpb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hnpb
      exact ⟨⟨⟨ha1, haU⟩, hb⟩, (Nat.Coprime.mul_right hcpa hcpb).symm.dvd_of_dvd_mul_left hdvd⟩
    · rintro ⟨⟨ha, hb⟩, hdvd⟩
      have hnpb : ¬ (p ∣ b) := fun hpb =>
        hp.ne_one (Nat.eq_one_of_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hpb (dvd_trans (dvd_mul_left b a) hdvd)) (dvd_refl p)))
      exact ⟨⟨⟨ha, hb⟩, dvd_mul_of_dvd_right hdvd p⟩, hnpb⟩
  have hyes : (∑ z ∈ S_pm.filter (fun z => p ∣ z.2), (moebius z.1 : ℝ) * (moebius z.2 : ℝ)) =
      -∑ w ∈ (Icc 1 U ×ˢ Icc 1 (V / p)).filter (fun w => w.1 * w.2 ∣ m'),
        (moebius w.1 : ℝ) * (moebius w.2 : ℝ) := by
    rw [← sum_neg_distrib]
    symm
    refine sum_bij' (fun w _ => (w.1, p * w.2)) (fun z _ => (z.1, z.2 / p)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b₁⟩ hw
      obtain ⟨hprod, hdvd⟩ := mem_filter.mp hw
      obtain ⟨ha, hb₁⟩ := mem_product.mp hprod
      obtain ⟨hb1, hbVp⟩ := mem_Icc.mp hb₁
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_Icc.mpr
        ⟨Nat.mul_pos hp.pos hb1, (Nat.mul_le_mul_left p hbVp).trans (Nat.mul_div_le V p)⟩⟩, ?_⟩,
        dvd_mul_right p b₁⟩
      rw [show a * (p * b₁) = p * (a * b₁) by ring]
      exact Nat.mul_dvd_mul_left p hdvd
    · rintro ⟨a, b⟩ hz
      obtain ⟨hz_pm, hpb⟩ := mem_filter.mp hz
      obtain ⟨hprod, hdvd⟩ := mem_filter.mp hz_pm
      obtain ⟨ha, hb⟩ := mem_product.mp hprod
      obtain ⟨hb1, hbV⟩ := mem_Icc.mp hb
      have hmul : p * (b / p) = b := Nat.mul_div_cancel' hpb
      have hdvd' : p * (a * (b / p)) ∣ p * m' := by
        rwa [show p * (a * (b / p)) = a * (p * (b / p)) by ring, hmul]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hb1 hpb) hp.pos, Nat.div_le_div_right hbV⟩⟩,
        (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'⟩
    · rintro ⟨a, b₁⟩ _; dsimp; rw [Nat.mul_div_right b₁ hp.pos]
    · rintro ⟨a, b⟩ hz; dsimp; rw [Nat.mul_div_cancel' (mem_filter.mp hz).2]
    · rintro ⟨a, b₁⟩ hw
      have hdvd : a * b₁ ∣ m' := (mem_filter.mp hw).2
      have hcp : Nat.Coprime p b₁ := hcop.symm.coprime_dvd_right (dvd_trans (dvd_mul_left b₁ a) hdvd)
      dsimp
      rw [isMultiplicative_moebius.map_mul_of_coprime hcp, Int.cast_mul,
        moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
      ring
  rw [hsplit, hno, hyes]; ring

theorem invCop_moebius_sum_bound {M W r a₀ : ℕ} {ε : ℝ}
    (hr1 : 1 ≤ r) (ha₀1 : 1 ≤ a₀)
    (hsfr : Squarefree r) (hsfa : Squarefree a₀) (hε : 0 ≤ ε)
    (he : ∀ R₁ ∈ (Nat.lcm r a₀).divisors, |plainInv (Nat.lcm r a₀ * M) (W / R₁)| ≤ ε) :
    |∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤
      ε * tau (Nat.lcm r a₀) / ((Nat.lcm r a₀ : ℝ) * (a₀ : ℝ)) := by
  let R := Nat.lcm r a₀
  have hsfR : Squarefree R := squarefree_lcm_of_squarefree hsfr hsfa
  have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
  have ha₀_dvd : a₀ ∣ R := Nat.dvd_lcm_right r a₀
  by_cases hcRM : Nat.Coprime R M
  · have hlcm_R : ∀ d₁ : ℕ, Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) = Nat.lcm d₁ (Nat.lcm R (a₀ ^ 2)) := by
      intro d₁; congr 1; apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd
          (dvd_trans (Nat.dvd_lcm_left r a₀) (Nat.dvd_lcm_left R (a₀ ^ 2)))
          (Nat.dvd_lcm_right R (a₀ ^ 2))
      · exact Nat.lcm_dvd
          (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
            (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
          (Nat.dvd_lcm_right r (a₀ ^ 2))
    simp_rw [hlcm_R]
    have hre : (∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm R (a₀ ^ 2)))) =
        (((R : ℝ) * (a₀ : ℝ))⁻¹) *
          ∑ R₁ ∈ R.divisors, (moebius R₁ : ℝ) * plainInv (R * M) (W / R₁) := by
      rw [mul_sum]
      calc (∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm R (a₀ ^ 2))))
          = ∑ d₁ ∈ (Icc 1 W).filter Squarefree,
              (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm R (a₀ ^ 2))) := by
            rw [sum_filter]; refine sum_congr rfl fun d₁ _ => ?_
            split_ifs with hsf
            · rfl
            · rw [moebius_eq_zero_of_not_squarefree hsf, Int.cast_zero, zero_mul]
        _ = ∑ z ∈ (indexes R W).filter (fun z => Squarefree (z.2 * z.1)),
              (((R : ℝ) * (a₀ : ℝ))⁻¹) *
                ((moebius (z.2 * z.1) : ℝ) * (if Nat.Coprime z.2 (R * M) then (z.2 : ℝ)⁻¹ else 0)) := by
            refine sum_bij' (fun d₁ _ => splitD R d₁) (fun z _ => z.2 * z.1) ?_ ?_ ?_ ?_ ?_
            · intro d₁ hd₁
              obtain ⟨hm, hs⟩ := mem_filter.mp hd₁
              obtain ⟨hi, he'⟩ := split_mem hR1 hm hs
              exact mem_filter.mpr ⟨hi, by rw [he']; exact hs⟩
            · intro z hz
              obtain ⟨hi, hs⟩ := mem_filter.mp hz
              exact mem_filter.mpr ⟨(merge hi).1, hs⟩
            · exact fun d₁ hd₁ => (split_mem hR1 (mem_filter.mp hd₁).1 (mem_filter.mp hd₁).2).2
            · exact fun _ hz => (merge (mem_filter.mp hz).1).2.1
            · intro d₁ hd₁
              obtain ⟨hm, hs⟩ := mem_filter.mp hd₁
              obtain ⟨hi, he'⟩ := split_mem hR1 hm hs
              obtain ⟨hs_prod, hb_cop, _⟩ := mem_filter.mp hi
              have hR₁_div := (mem_product.mp hs_prod).1
              have hsfb : Squarefree (splitD R d₁).2 :=
                hs.squarefree_of_dvd ⟨(splitD R d₁).1, he'.symm⟩
              have hsf_Rb : Squarefree (R * (splitD R d₁).2) :=
                (Nat.squarefree_mul hb_cop.symm).mpr ⟨hsfR, hsfb⟩
              have ha₀_Rb : a₀ ∣ R * (splitD R d₁).2 := dvd_mul_of_dvd_left ha₀_dvd _
              have hlcm_eq : Nat.lcm d₁ (Nat.lcm R (a₀ ^ 2)) = R * a₀ * (splitD R d₁).2 := by
                conv_lhs => rw [← he']
                rw [← Nat.lcm_assoc, lcm_linear_value hR₁_div hb_cop,
                  lcm_sq_of_squarefree_dvd hsf_Rb ha₀_Rb]; ring
              rw [hlcm_eq, he']; unfold invCop
              have hcop_iff : Nat.Coprime (R * a₀ * (splitD R d₁).2) M ↔
                  Nat.Coprime (splitD R d₁).2 (R * M) := by
                rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
                exact ⟨fun ⟨⟨_, _⟩, hbM⟩ => ⟨hb_cop, hbM⟩,
                       fun ⟨_, hbM⟩ => ⟨⟨hcRM, hcRM.coprime_dvd_left ha₀_dvd⟩, hbM⟩⟩
              by_cases hcb : Nat.Coprime (splitD R d₁).2 (R * M)
              · rw [if_pos (hcop_iff.mpr hcb), if_pos hcb]; push_cast; ring
              · rw [if_neg (fun h => hcb (hcop_iff.mp h)), if_neg hcb]; ring
        _ = ∑ z ∈ indexes R W,
              (((R : ℝ) * (a₀ : ℝ))⁻¹) *
                ((moebius (z.2 * z.1) : ℝ) * (if Nat.Coprime z.2 (R * M) then (z.2 : ℝ)⁻¹ else 0)) := by
            apply sum_subset (filter_subset _ _)
            intro z _ hnot
            have hns : ¬ Squarefree (z.2 * z.1) := fun hs => hnot (mem_filter.mpr ⟨by assumption, hs⟩)
            rw [moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_mul, mul_zero]
        _ = _ := by
            rw [← mul_sum,
              sum_rows R W (fun R₁ b => (moebius (b * R₁) : ℝ) *
                (if Nat.Coprime b (R * M) then (b : ℝ)⁻¹ else 0)),
              mul_sum]
            refine sum_congr rfl fun R₁ hR₁ => ?_
            unfold plainInv
            have hfilt_b : (Icc 1 (W / R₁)).filter (fun b => Nat.Coprime b (R * M)) =
                ((Icc 1 (W / R₁)).filter (fun b => b.Coprime R)).filter (fun b => b.Coprime M) := by
              ext b; simp only [mem_filter, Nat.coprime_mul_iff_right]; tauto
            conv_rhs => rw [hfilt_b, sum_filter, mul_sum, mul_sum]
            rw [mul_sum]
            refine sum_congr rfl fun b hb => ?_
            have hbR : b.Coprime R := (mem_filter.mp hb).2
            have hc_bR₁ : b.Coprime R₁ := hbR.of_dvd_right (Nat.mem_divisors.mp hR₁).1
            have ha_iff : Nat.Coprime b (R * M) ↔ b.Coprime M :=
              ⟨fun h => (Nat.coprime_mul_iff_right.mp h).2,
               fun h => Nat.coprime_mul_iff_right.mpr ⟨hbR, h⟩⟩
            rw [isMultiplicative_moebius.map_mul_of_coprime hc_bR₁, Int.cast_mul]
            by_cases hbM : b.Coprime M
            · rw [if_pos (ha_iff.mpr hbM), if_pos hbM]; ring
            · rw [if_neg (fun h => hbM (ha_iff.mp h)), if_neg hbM]; ring
    rw [hre, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((R : ℝ) * (a₀ : ℝ))⁻¹)]
    have hsum : |∑ R₁ ∈ R.divisors, (moebius R₁ : ℝ) * plainInv (R * M) (W / R₁)| ≤ tau R * ε := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ ε fun R₁ hR₁ => ?_).trans ?_
      · have hmu : |(moebius R₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        rw [abs_mul]; exact (mul_le_mul hmu (he R₁ hR₁) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [nsmul_eq_mul, tau]
    calc (((R : ℝ) * (a₀ : ℝ))⁻¹) * _ ≤ (((R : ℝ) * (a₀ : ℝ))⁻¹) * (tau R * ε) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε * tau R / ((R : ℝ) * (a₀ : ℝ)) := by ring
  · have hzero : (∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))) = 0 := by
      refine sum_eq_zero fun d₁ _ => ?_
      unfold invCop
      have hnc : ¬ Nat.Coprime (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) M := by
        intro hc
        have hR_dvd : R ∣ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) :=
          dvd_trans (Nat.lcm_dvd (Nat.dvd_lcm_left r (a₀ ^ 2))
            (dvd_trans (dvd_pow_self a₀ (by decide)) (Nat.dvd_lcm_right r (a₀ ^ 2))))
            (Nat.dvd_lcm_right d₁ _)
        exact hcRM (hc.coprime_dvd_left hR_dvd)
      rw [if_neg hnc, mul_zero]
    rw [hzero, abs_zero]
    exact div_nonneg (mul_nonneg hε (tau_nonneg R)) (by positivity)

/-- Building Block A for `D_{f_R}(p)`: coprime evaluation of `sqSieve Z₀ * W_{ρ'} * low(·, W)` on `(Y_p, X_p]`. -/
theorem sieved_low_coprime_approx
    {X M T Z₀ W Y_p X_p : ℕ} {ε_log ε_plain : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hM1 : 1 ≤ M)
    (hT1 : 1 ≤ T) (hZ1 : 1 ≤ Z₀) (hTTZ_X : T * T * Z₀ ≤ X)
    (hWX : W ≤ X) (hWTZ : 1 ≤ W / (T * T * Z₀))
    (hYp_Xp : Y_p ≤ X_p)
    (ρ' : ℕ → ℝ) (hρ'_sf : ∀ v, ¬ Squarefree v → ρ' v = 0)
    (hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ 2)
    (hε_log : 0 ≤ ε_log) (hε_plain : 0 ≤ ε_plain)
    (hlogInv : |logInv M W - (M : ℝ) / (M.totient : ℝ)| ≤ ε_log)
    (hplain_W : ∀ R ∈ Icc 2 (T * T * Z₀), ∀ u ∈ Icc (W / R) W, |plainInv (R * M) u| ≤ ε_plain) :
    |(∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * WeightedPan.low m' W) -
      (ρ' 1) ^ 2 * ((X_p - Y_p : ℕ) : ℝ)| ≤
      4 * ((X_p - Y_p : ℕ) : ℝ) *
        (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) +
      64 * ((T * T * Z₀ * W : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
  have _ := hε_log
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_X
  have hZ_X : Z₀ ≤ X := (Nat.le_mul_of_pos_left Z₀ (Nat.mul_pos hT1 hT1)).trans hTTZ_X
  have hρ'1_sq : (ρ' 1) ^ 2 ≤ 4 := by
    have h1 : |ρ' 1| ≤ 2 := hρ'_bd 1 (mem_Icc.mpr ⟨le_rfl, hT1⟩)
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by norm_num)
  have hr_tau2 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) ≤
      16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
    (tau_pow_sum 2 (T * T)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) ((hmono hTT_X).trans hHX) 4)
        (Nat.cast_nonneg _)).trans_eq (by ring))
  have hr_inv3 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))).trans
      ((tau_pow_inv_sum 3 X).trans ((pow_le_pow_left₀ (hpos X) hHX 8).trans_eq (mul_pow 2 _ 8)))
  have ha_inv1 : (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
      (fun _ _ _ => mul_nonneg (tau_nonneg _) (by positivity))).trans
      (by simpa using ((tau_pow_inv_sum 1 X).trans
        ((pow_le_pow_left₀ (hpos X) hHX 2).trans_eq (mul_pow 2 _ 2))))
  let dens : ℝ := ((X_p - Y_p : ℕ) : ℝ) * ((M.totient : ℝ) / (M : ℝ))
  have hdens_nn : 0 ≤ dens := by dsimp [dens]; positivity
  have hdens_le : dens ≤ ((X_p - Y_p : ℕ) : ℝ) := by
    dsimp [dens]
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    have h2 : (M.totient : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast Nat.totient_le M)
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have hfub : (∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' * WeightedPan.low m' W) =
      ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ *
            (copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) := by
    have hpt : ∀ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * WeightedPan.low m' W =
        ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₀ ∈ Icc 2 W,
          if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then
            selbergLambda T ρ' r * ((moebius a₀ : ℝ) * weight d₀)
          else 0 := by
      intro m' hm'
      have hm0 : 0 < m' := lt_of_le_of_lt (Nat.zero_le Y_p) (mem_Ioc.mp (mem_filter.mp hm').1).1
      rw [presieve_divisor_expansion hm0 ρ']
      have hset_r : m'.divisors.filter (fun r => r ≤ T * T) =
          (Icc 1 (T * T)).filter (fun r => r ∣ m') := by
        ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
               fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
      rw [hset_r, sum_filter]; unfold WeightedPan.low
      rw [mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_mul, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases hr : r ∣ m' <;> by_cases ha : a₀ ^ 2 ∣ m' <;> by_cases hd₀ : d₀ ∣ m' <;>
        simp [hr, ha, hd₀]
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
    rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
    unfold copLatticeCount
    have hcard_eq : (((Ioc Y_p X_p).filter
        (fun m' => Nat.ModEq 1 m' M ∧ Nat.Coprime m' M ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℝ) =
        ∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
          if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then (1 : ℝ) else 0 := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext m'; simp [Nat.modEq_one]
    rw [hcard_eq, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun m' _ => by split_ifs <;> ring
  rw [hfub]
  let Main : ℝ := dens * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
    ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
      ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))
  have hrem : |(∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₀ ∈ Icc 2 W, weight d₀ *
          (copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ)) - Main| ≤
      64 * ((T * T * Z₀ * W : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
    dsimp [Main]
    have hrew : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ *
            (copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ)) -
        dens * (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
        ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ *
              ((copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) -
                dens * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₀ _ => by ring
    rw [hrew]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper_r : ∀ r ∈ Icc 1 (T * T),
        |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ *
            ((copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) -
              dens * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))))| ≤
        4 * (tau r) ^ 2 * ((Z₀ : ℝ) * ((W : ℝ) * Real.log (X : ℝ) * ((exceptional M).card : ℝ))) := by
      intro r hr
      have hr1 := (mem_Icc.mp hr).1
      have hlam := selbergLambda_abs_le_tau_sq T ρ' zero_le_two hρ'_bd hr1
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hlam
      rw [abs_mul]; refine mul_le_mul hlam ?_ (abs_nonneg _) (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ ((W : ℝ) * Real.log (X : ℝ) * ((exceptional M).card : ℝ))
        fun a₀ ha₀ => ?_).trans ?_
      · have ha₀1 := (mem_Icc.mp ha₀).1
        have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ) * ((exceptional M).card : ℝ))
          fun d₀ hd₀ => ?_).trans ?_
        · obtain ⟨hd₀2, hd₀W⟩ := mem_Icc.mp hd₀
          have hL1 : 1 ≤ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
            Nat.lcm_pos (by omega) (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
          have hlat := copLatticeCount_approx hM1 le_rfl hL1 (Nat.coprime_one_left M) hYp_Xp
          have hlat' : |(copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) -
              dens * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
              ((exceptional M).card : ℝ) := by
            unfold invCop; dsimp [dens]
            rw [one_mul, Nat.cast_one, div_one] at hlat
            simpa only [mul_ite, mul_zero, div_eq_mul_inv] using hlat
          rw [abs_mul]
          exact mul_le_mul (BadModulus.weight_bound (by omega) (hd₀W.trans hWX))
            hlat' (abs_nonneg _) hlog_pos.le
        · rw [nsmul_eq_mul, Nat.card_Icc]
          have hcW : ((W + 1 - 2 : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast (show W + 1 - 2 ≤ W by omega)
          calc ((W + 1 - 2 : ℕ) : ℝ) * (Real.log (X : ℝ) * ((exceptional M).card : ℝ))
              ≤ (W : ℝ) * (Real.log (X : ℝ) * ((exceptional M).card : ℝ)) :=
                mul_le_mul_of_nonneg_right hcW (by positivity)
            _ = _ := by ring
      · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc (∑ r ∈ Icc 1 (T * T), _)
        ≤ ∑ r ∈ Icc 1 (T * T),
            4 * (tau r) ^ 2 * ((Z₀ : ℝ) * ((W : ℝ) * Real.log (X : ℝ) * ((exceptional M).card : ℝ))) :=
          sum_le_sum hper_r
      _ = 4 * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) *
            ((Z₀ : ℝ) * ((W : ℝ) * Real.log (X : ℝ) * ((exceptional M).card : ℝ))) := by
          rw [← sum_mul, ← mul_sum]
      _ ≤ 4 * (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) *
            ((Z₀ : ℝ) * ((W : ℝ) * Real.log (X : ℝ) * ((exceptional M).card : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_tau2 zero_le_four) (by positivity)
      _ = 64 * ((T * T * Z₀ * W : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5 := by
          push_cast; ring
  have hmain : |Main - (ρ' 1) ^ 2 * ((X_p - Y_p : ℕ) : ℝ)| ≤
      4 * ((X_p - Y_p : ℕ) : ℝ) *
        (ε_log + 3 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) := by
    let P_box := Icc 1 (T * T) ×ˢ Icc 1 Z₀
    have h11_mem : (1, 1) ∈ P_box :=
      mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.mul_pos hT1 hT1⟩, mem_Icc.mpr ⟨le_rfl, hZ1⟩⟩
    have hbox_eq : Main =
        dens * ((ρ' 1) ^ 2 * logInv M W) +
        dens * ∑ z ∈ P_box.erase (1, 1),
          selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2))) := by
      dsimp only [Main]
      have hprod : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
          ∑ z ∈ P_box, selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2))) := by
        dsimp only [P_box]
        rw [sum_product]
        refine sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      have hterm11 : selbergLambda T ρ' (1, 1).1 * (moebius (1, 1).2 : ℝ) *
          (∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm (1, 1).1 ((1, 1).2 ^ 2)))) =
          (ρ' 1) ^ 2 * logInv M W := by
        dsimp only
        rw [selbergLambda_one_sq hT1 ρ', moebius_apply_one, Int.cast_one, mul_one]
        have hlcm1 : ∀ d₀, Nat.lcm d₀ (Nat.lcm 1 (1 ^ 2)) = d₀ := fun d₀ => by simp
        simp_rw [hlcm1]
        rw [invCop_low_r1]
      rw [hprod, ← add_sum_erase _ _ h11_mem, hterm11]; ring
    rw [hbox_eq]
    have hdens_id : (ρ' 1) ^ 2 * ((X_p - Y_p : ℕ) : ℝ) =
        dens * ((ρ' 1) ^ 2 * ((M : ℝ) / (M.totient : ℝ))) := by
      dsimp [dens]
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      have hMt_ne : (M.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM1).ne'
      field_simp [hM_ne, hMt_ne]; ring
    rw [hdens_id]
    have hcomb : (dens * ((ρ' 1) ^ 2 * logInv M W) +
        dens * ∑ z ∈ P_box.erase (1, 1),
          selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2)))) -
        dens * ((ρ' 1) ^ 2 * ((M : ℝ) / (M.totient : ℝ))) =
        dens * ((ρ' 1) ^ 2 * (logInv M W - (M : ℝ) / (M.totient : ℝ))) +
        dens * ∑ z ∈ P_box.erase (1, 1),
          selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2))) := by ring
    rw [hcomb]
    have hgt1 : |∑ z ∈ P_box.erase (1, 1),
        selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2)))| ≤
        12 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hper_z : ∀ z ∈ P_box.erase (1, 1),
          |selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
            ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2)))| ≤
          (12 * ε_plain * Real.log (X : ℝ)) *
            (((tau z.1) ^ 3 * (z.1 : ℝ)⁻¹) * (tau z.2 * (z.2 : ℝ)⁻¹)) := by
        intro z hz
        obtain ⟨hne11, hz_mem⟩ := mem_erase.mp hz
        obtain ⟨hr, ha₀⟩ := mem_product.mp hz_mem
        obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
        obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
        have hrhs_nn : 0 ≤ (12 * ε_plain * Real.log (X : ℝ)) *
            (((tau z.1) ^ 3 * (z.1 : ℝ)⁻¹) * (tau z.2 * (z.2 : ℝ)⁻¹)) :=
          mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))
              (mul_nonneg (tau_nonneg _) (by positivity)))
        by_cases hsfr : Squarefree z.1
        · by_cases hsfa : Squarefree z.2
          · let R := Nat.lcm z.1 z.2
            have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
            have hR2 : 2 ≤ R := by
              by_contra hlt2; have hR_eq1 : R = 1 := by omega
              exact hne11 (Prod.ext (Nat.eq_one_of_dvd_one (hR_eq1 ▸ Nat.dvd_lcm_left z.1 z.2))
                (Nat.eq_one_of_dvd_one (hR_eq1 ▸ Nat.dvd_lcm_right z.1 z.2)))
            have hR_le : R ≤ T * T * Z₀ := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
            have hann := invCop_low_gt1_annihilation (M := M) hsfr hsfa hR2
              (hR_le.trans hTTZ_X) hWX (hWTZ.trans (Nat.div_le_div_left hR_le hR1))
              (hplain_W R (mem_Icc.mpr ⟨hR2, hR_le⟩))
            have hlam := selbergLambda_abs_le_tau_sq T ρ' zero_le_two hρ'_bd hr1
            rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hlam
            have hmu : |(moebius z.2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            have htauR : tau R ≤ tau z.1 * tau z.2 := by
              have hdiv_sub : R.divisors ⊆ (z.1 * z.2).divisors := fun u hu => by
                rw [Nat.mem_divisors] at hu ⊢
                exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul z.1 z.2), (Nat.mul_pos hr1 ha₀1).ne'⟩
              exact (show tau R ≤ tau (z.1 * z.2) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                (VaughanDivisors.submul z.1 z.2)
            have hr_le_R : (z.1 : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hR1 (Nat.dvd_lcm_left z.1 z.2)
            have hinvR : ((R : ℝ) * (z.2 : ℝ))⁻¹ ≤ ((z.1 : ℝ) * (z.2 : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hr_le_R (Nat.cast_nonneg z.2))
            rw [abs_mul, abs_mul]
            calc |selbergLambda T ρ' z.1| * |(moebius z.2 : ℝ)| * _
                ≤ (4 * (tau z.1) ^ 2) * 1 *
                    (3 * ε_plain * Real.log (X : ℝ) * (tau z.1 * tau z.2) *
                      ((z.1 : ℝ) * (z.2 : ℝ))⁻¹) := by
                  refine mul_le_mul (mul_le_mul hlam hmu (abs_nonneg _) (by positivity)) ?_
                    (abs_nonneg _) (by positivity)
                  rw [div_eq_mul_inv] at hann
                  exact hann.trans (mul_le_mul (mul_le_mul_of_nonneg_left htauR (by positivity)) hinvR
                    (by positivity) (mul_nonneg (by positivity) (mul_nonneg (tau_nonneg _) (tau_nonneg _))))
              _ = _ := by rw [mul_inv]; ring
          · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, mul_zero, zero_mul, abs_zero]
            exact hrhs_nn
        · rw [selbergLambda_zero_of_not_squarefree T ρ' hρ'_sf hsfr, zero_mul, zero_mul, abs_zero]
          exact hrhs_nn
      calc (∑ z ∈ P_box.erase (1, 1), _)
          ≤ ∑ z ∈ P_box, (12 * ε_plain * Real.log (X : ℝ)) *
              (((tau z.1) ^ 3 * (z.1 : ℝ)⁻¹) * (tau z.2 * (z.2 : ℝ)⁻¹)) :=
            (sum_le_sum hper_z).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              (fun _ _ _ => mul_nonneg (by positivity)
                (mul_nonneg (mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))
                  (mul_nonneg (tau_nonneg _) (by positivity)))))
        _ = (12 * ε_plain * Real.log (X : ℝ)) *
              (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) *
              (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
            dsimp [P_box]; rw [← mul_sum, sum_product]; simp_rw [← mul_sum]; rw [← sum_mul, ← mul_assoc]
        _ ≤ (12 * ε_plain * Real.log (X : ℝ)) *
              ((2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8) *
              ((2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_inv3 (by positivity)) ha_inv1
              (sum_nonneg fun _ _ => mul_nonneg (tau_nonneg _) (by positivity)) (by positivity)
        _ = 12 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11 := by ring
    have h1_abs : |dens * ((ρ' 1) ^ 2 * (logInv M W - (M : ℝ) / (M.totient : ℝ)))| ≤
        ((X_p - Y_p : ℕ) : ℝ) * (4 * ε_log) := by
      rw [abs_mul (a := dens), abs_of_nonneg hdens_nn, abs_mul (a := (ρ' 1) ^ 2),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hdens_le (mul_le_mul hρ'1_sq hlogInv (abs_nonneg _) zero_le_four)
        (by positivity) (Nat.cast_nonneg _)
    have h2_abs : |dens * ∑ z ∈ P_box.erase (1, 1),
        selbergLambda T ρ' z.1 * (moebius z.2 : ℝ) *
          ∑ d₀ ∈ Icc 2 W, weight d₀ * invCop M (Nat.lcm d₀ (Nat.lcm z.1 (z.2 ^ 2)))| ≤
        ((X_p - Y_p : ℕ) : ℝ) * (12 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 11) := by
      rw [abs_mul (a := dens), abs_of_nonneg hdens_nn]
      exact mul_le_mul hdens_le hgt1 (abs_nonneg _) (Nat.cast_nonneg _)
    exact (abs_add_le _ _).trans ((add_le_add h1_abs h2_abs).trans_eq (by ring))
  exact (abs_sub_le _ Main _).trans ((add_le_add hrem hmain).trans_eq (by ring))

/-- Building Block B for `D_{f_R}(p)`: coprime cancellation of `sqSieve Z₀ * W_{ρ'} * ∑_{d₁ ≤ W, d₁ ∣ m'} μ(d₁)`. -/
theorem sieved_moebius_coprime_bound
    {X M T Z₀ W Y_p X_p : ℕ} {ε_plain : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hM1 : 1 ≤ M)
    (hT1 : 1 ≤ T) (hZ1 : 1 ≤ Z₀) (hTTZ_X : T * T * Z₀ ≤ X)
    (hYp_Xp : Y_p ≤ X_p)
    (ρ' : ℕ → ℝ) (hρ'_sf : ∀ v, ¬ Squarefree v → ρ' v = 0)
    (hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ 2)
    (hε_plain : 0 ≤ ε_plain)
    (hplain_W : ∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₁ ∈ R.divisors, |plainInv (R * M) (W / R₁)| ≤ ε_plain) :
    |∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' * (∑ d₁ ∈ Icc 1 W, if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)| ≤
      4 * (2 : ℝ) ^ 10 * ((X_p - Y_p : ℕ) : ℝ) * ε_plain * (Real.log (X : ℝ)) ^ 10 +
      64 * ((T * T * Z₀ * W : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_X
  have hZ_X : Z₀ ≤ X := (Nat.le_mul_of_pos_left Z₀ (Nat.mul_pos hT1 hT1)).trans hTTZ_X
  have hr_tau2 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) ≤
      16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
    (tau_pow_sum 2 (T * T)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) ((hmono hTT_X).trans hHX) 4)
        (Nat.cast_nonneg _)).trans_eq (by ring))
  have hr_inv3 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 3) (by positivity))).trans
      ((tau_pow_inv_sum 3 X).trans ((pow_le_pow_left₀ (hpos X) hHX 8).trans_eq (mul_pow 2 _ 8)))
  have ha_inv1 : (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) ≤
      (2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
      (fun _ _ _ => mul_nonneg (tau_nonneg _) (by positivity))).trans
      (by simpa using ((tau_pow_inv_sum 1 X).trans
        ((pow_le_pow_left₀ (hpos X) hHX 2).trans_eq (mul_pow 2 _ 2))))
  let dens : ℝ := ((X_p - Y_p : ℕ) : ℝ) * ((M.totient : ℝ) / (M : ℝ))
  have hdens_nn : 0 ≤ dens := by dsimp [dens]; positivity
  have hdens_le : dens ≤ ((X_p - Y_p : ℕ) : ℝ) := by
    dsimp [dens]
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    exact (mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr (by exact_mod_cast Nat.totient_le M))
      (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have hfub : (∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' * (∑ d₁ ∈ Icc 1 W, if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)) =
      ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
            (copLatticeCount M 1 (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) := by
    have hpt : ∀ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * (∑ d₁ ∈ Icc 1 W, if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) =
        ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₁ ∈ Icc 1 W,
          if Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m' then
            selbergLambda T ρ' r * ((moebius a₀ : ℝ) * (moebius d₁ : ℝ))
          else 0 := by
      intro m' hm'
      have hm0 : 0 < m' := lt_of_le_of_lt (Nat.zero_le Y_p) (mem_Ioc.mp (mem_filter.mp hm').1).1
      rw [presieve_divisor_expansion hm0 ρ']
      have hset_r : m'.divisors.filter (fun r => r ≤ T * T) =
          (Icc 1 (T * T)).filter (fun r => r ∣ m') := by
        ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
               fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
      rw [hset_r, sum_filter, mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_mul, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
      rw [mul_sum, mul_sum]; refine sum_congr rfl fun d₁ _ => ?_
      simp only [Nat.lcm_dvd_iff]
      by_cases hr : r ∣ m' <;> by_cases ha : a₀ ^ 2 ∣ m' <;> by_cases hd₁ : d₁ ∣ m' <;>
        simp [hr, ha, hd₁]
    rw [sum_congr rfl hpt, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
    rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d₁ _ => ?_
    unfold copLatticeCount
    have hcard_eq : (((Ioc Y_p X_p).filter
        (fun m' => Nat.ModEq 1 m' M ∧ Nat.Coprime m' M ∧ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℝ) =
        ∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
          if Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) ∣ m' then (1 : ℝ) else 0 := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext m'; simp [Nat.modEq_one]
    rw [hcard_eq, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun m' _ => by split_ifs <;> ring
  rw [hfub]
  let Main : ℝ := dens * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
    ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
      ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))
  have hrem : |(∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
          (copLatticeCount M 1 (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ)) - Main| ≤
      64 * ((T * T * Z₀ * W : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    dsimp [Main]
    have hrew : (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
            (copLatticeCount M 1 (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ)) -
        dens * (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))) =
        ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
              ((copLatticeCount M 1 (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) -
                dens * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))) := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₁ _ => by ring
    rw [hrew]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper_r : ∀ r ∈ Icc 1 (T * T),
        |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
            ((copLatticeCount M 1 (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) -
              dens * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))))| ≤
        4 * (tau r) ^ 2 * ((Z₀ : ℝ) * ((W : ℝ) * ((exceptional M).card : ℝ))) := by
      intro r hr
      have hr1 := (mem_Icc.mp hr).1
      have hlam := selbergLambda_abs_le_tau_sq T ρ' zero_le_two hρ'_bd hr1
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hlam
      rw [abs_mul]; refine mul_le_mul hlam ?_ (abs_nonneg _) (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ ((W : ℝ) * ((exceptional M).card : ℝ)) fun a₀ ha₀ => ?_).trans ?_
      · have ha₀1 := (mem_Icc.mp ha₀).1
        have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_card_nsmul _ _ ((exceptional M).card : ℝ) fun d₁ hd₁ => ?_).trans ?_
        · have hd₁1 := (mem_Icc.mp hd₁).1
          have hL1 : 1 ≤ Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)) :=
            Nat.lcm_pos hd₁1 (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
          have hlat := copLatticeCount_approx hM1 le_rfl hL1 (Nat.coprime_one_left M) hYp_Xp
          have hlat' : |(copLatticeCount M 1 (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ) -
              dens * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤ ((exceptional M).card : ℝ) := by
            unfold invCop; dsimp [dens]
            rw [one_mul, Nat.cast_one, div_one] at hlat
            simpa only [mul_ite, mul_zero, div_eq_mul_inv] using hlat
          have hmu1 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          rw [abs_mul]; exact (mul_le_mul hmu1 hlat' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc (∑ r ∈ Icc 1 (T * T), _)
        ≤ 4 * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) *
            ((Z₀ : ℝ) * ((W : ℝ) * ((exceptional M).card : ℝ))) := by
          refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
      _ ≤ 4 * (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) *
            ((Z₀ : ℝ) * ((W : ℝ) * ((exceptional M).card : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_tau2 zero_le_four) (by positivity)
      _ = 64 * ((T * T * Z₀ * W : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
          push_cast; ring
  have hmain : |Main| ≤ 4 * (2 : ℝ) ^ 10 * ((X_p - Y_p : ℕ) : ℝ) * ε_plain * (Real.log (X : ℝ)) ^ 10 := by
    dsimp [Main]; rw [abs_mul, abs_of_nonneg hdens_nn]
    have hsum : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤
        4 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 10 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hper_r : ∀ r ∈ Icc 1 (T * T),
          |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤
          (4 * ε_plain) * ((tau r) ^ 3 * (r : ℝ)⁻¹) * (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
        intro r hr
        obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
        have hsum_a_nn : 0 ≤ ∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹ :=
          sum_nonneg fun _ _ => mul_nonneg (tau_nonneg _) (by positivity)
        by_cases hsfr : Squarefree r
        · have hlam := selbergLambda_abs_le_tau_sq T ρ' zero_le_two hρ'_bd hr1
          rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hlam
          rw [abs_mul]
          have ha_bd : |∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) * invCop M (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2)))| ≤
              (ε_plain * tau r * (r : ℝ)⁻¹) * ∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹ := by
            rw [mul_sum]
            refine (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum (g := fun a₀ => (ε_plain * tau r * (r : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹))
                fun a₀ ha₀ => ?_)
            obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
            have hra_nn : 0 ≤ (ε_plain * tau r * (r : ℝ)⁻¹) * (tau a₀ * (a₀ : ℝ)⁻¹) :=
              mul_nonneg (mul_nonneg (mul_nonneg hε_plain (tau_nonneg r)) (by positivity))
                (mul_nonneg (tau_nonneg a₀) (by positivity))
            by_cases hsfa : Squarefree a₀
            · let R := Nat.lcm r a₀
              have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
              have hR_le : R ≤ T * T * Z₀ := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
              have hb := invCop_moebius_sum_bound (M := M) (W := W) hr1 ha₀1 hsfr hsfa hε_plain
                (hplain_W R (mem_Icc.mpr ⟨hR1, hR_le⟩))
              have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have htauR : tau R ≤ tau r * tau a₀ := by
                have hdiv_sub : R.divisors ⊆ (r * a₀).divisors := fun u hu => by
                  rw [Nat.mem_divisors] at hu ⊢
                  exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul r a₀), (Nat.mul_pos hr1 ha₀1).ne'⟩
                exact (show tau R ≤ tau (r * a₀) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                  (VaughanDivisors.submul r a₀)
              have hr_le_R : (r : ℝ) ≤ (R : ℝ) := by
                exact_mod_cast Nat.le_of_dvd hR1 (Nat.dvd_lcm_left r a₀)
              have hinvR : ((R : ℝ) * (a₀ : ℝ))⁻¹ ≤ ((r : ℝ) * (a₀ : ℝ))⁻¹ :=
                inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hr_le_R (Nat.cast_nonneg a₀))
              rw [div_eq_mul_inv] at hb
              rw [abs_mul]
              calc |(moebius a₀ : ℝ)| * _
                  ≤ 1 * (ε_plain * (tau r * tau a₀) * ((r : ℝ) * (a₀ : ℝ))⁻¹) :=
                    mul_le_mul hmu (hb.trans (mul_le_mul
                      (mul_le_mul_of_nonneg_left htauR hε_plain) hinvR
                      (by positivity) (mul_nonneg hε_plain (mul_nonneg (tau_nonneg r) (tau_nonneg a₀)))))
                      (abs_nonneg _) zero_le_one
                _ = _ := by rw [mul_inv]; ring
            · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, zero_mul, abs_zero]
              exact hra_nn
          calc |selbergLambda T ρ' r| * _
              ≤ (4 * (tau r) ^ 2) * ((ε_plain * tau r * (r : ℝ)⁻¹) * ∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) :=
                mul_le_mul hlam ha_bd (abs_nonneg _) (mul_nonneg zero_le_four (sq_nonneg _))
            _ = _ := by ring
        · rw [selbergLambda_zero_of_not_squarefree T ρ' hρ'_sf hsfr, zero_mul, abs_zero]
          exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (tau_nonneg r) 3) (by positivity)))
            hsum_a_nn
      calc (∑ r ∈ Icc 1 (T * T), _)
          ≤ (4 * ε_plain) * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 3 * (r : ℝ)⁻¹) *
              (∑ a₀ ∈ Icc 1 Z₀, tau a₀ * (a₀ : ℝ)⁻¹) := by
            refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
        _ ≤ (4 * ε_plain) * ((2 : ℝ) ^ 8 * (Real.log (X : ℝ)) ^ 8) *
              ((2 : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_inv3 (by positivity)) ha_inv1
              (sum_nonneg fun _ _ => mul_nonneg (tau_nonneg _) (by positivity)) (by positivity)
        _ = 4 * (2 : ℝ) ^ 10 * ε_plain * (Real.log (X : ℝ)) ^ 10 := by ring
    exact (mul_le_mul hdens_le hsum (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  have htri := abs_sub_le
    (∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
      ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
        ∑ d₁ ∈ Icc 1 W, (moebius d₁ : ℝ) *
          (copLatticeCount M 1 (Nat.lcm d₁ (Nat.lcm r (a₀ ^ 2))) Y_p X_p : ℝ)) Main 0
  rw [sub_zero, sub_zero] at htri
  linarith [htri, hrem, hmain]

/-- Building Block C for `D_{f_R}(p)`: coprime cancellation of `sqSieve Z₀ * W_{ρ'} * muTypeI U V' * (log p + log m')`. -/
theorem sieved_muTypeI_coprime_bound
    {X M T U V' Y Z₀ p Y_p X_p : ℕ} {ε_plain : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hM1 : 1 ≤ M)
    (hT1 : 1 ≤ T) (hZ1 : 1 ≤ Z₀) (hTTZ_X : T * T * Z₀ ≤ X)
    (hUX : U ≤ X) (hV'X : V' ≤ X) (hYX : Y ≤ X) (hUV'_Y : U * V' ≤ Y)
    (hp1 : 1 ≤ p) (hpX : p ≤ X)
    (hYp1 : 1 ≤ Y_p) (hYp_Xp : Y_p ≤ X_p) (hXp_X : X_p ≤ X)
    (ρ' : ℕ → ℝ) (hρ'_sf : ∀ v, ¬ Squarefree v → ρ' v = 0)
    (hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ 2)
    (hε_plain : 0 ≤ ε_plain)
    (hV'_or_U :
      (∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₂ ∈ R.divisors, |plainInv (R * M) (V' / R₂)| ≤ ε_plain) ∨
      (∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₁ ∈ R.divisors, |plainInv (R * M) (U / R₁)| ≤ ε_plain)) :
    |∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        boundedSqPresieve T ρ' m' * muTypeI U V' m' *
          (Real.log (p : ℝ) + Real.log (m' : ℝ))| ≤
      24 * (2 : ℝ) ^ 20 * ((X_p - Y_p : ℕ) : ℝ) * ε_plain * (Real.log (X : ℝ)) ^ 22 +
      768 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 7 := by
  by_cases hV'0 : V' = 0
  · subst hV'0
    have hzero : ∀ m' : ℕ, muTypeI U 0 m' = 0 := by
      intro m'; unfold muTypeI; rw [mul_zero]
      have h0 : ∀ d ∈ m'.divisors.filter (fun d => d ≤ 0), gammaUV U 0 d = 0 := by
        intro d hd; exfalso
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (mem_filter.mp hd).2
        exact (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne' hd0
      rw [sum_eq_zero h0, neg_zero]
    simp_rw [hzero, mul_zero, zero_mul, sum_const_zero, abs_zero]
    positivity
  · have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
    have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
    have hTT_X : T * T ≤ X := (Nat.le_mul_of_pos_right (T * T) hZ1).trans hTTZ_X
    have hZ_X : Z₀ ≤ X := (Nat.le_mul_of_pos_left Z₀ (Nat.mul_pos hT1 hT1)).trans hTTZ_X
    have hr_tau2 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) ≤
        16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4 :=
      (tau_pow_sum 2 (T * T)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos _) ((hmono hTT_X).trans hHX) 4)
          (Nat.cast_nonneg _)).trans_eq (by ring))
    have hr_inv4 : (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r : ℝ)⁻¹) ≤
        (2 : ℝ) ^ 16 * (Real.log (X : ℝ)) ^ 16 :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hTT_X)
        (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 4) (by positivity))).trans
        ((tau_pow_inv_sum 4 X).trans ((pow_le_pow_left₀ (hpos X) hHX 16).trans_eq (mul_pow 2 _ 16)))
    have ha_inv2 : (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) ≤
        (2 : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 4 :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hZ_X)
        (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 2) (by positivity))).trans
        ((tau_pow_inv_sum 2 X).trans ((pow_le_pow_left₀ (hpos X) hHX 4).trans_eq (mul_pow 2 _ 4)))
    let c_I (m' : ℕ) : ℝ :=
      if Nat.Coprime m' M then
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * muTypeI U V' m'
      else 0
    let E₀ : ℝ := 8 * (2 : ℝ) ^ 20 * ((X_p - Y_p : ℕ) : ℝ) * ε_plain * (Real.log (X : ℝ)) ^ 21 +
      256 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 6
    have hE₀_nn : 0 ≤ E₀ := by dsimp [E₀]; positivity
    have hpref : ∀ s ∈ Icc Y_p X_p, |∑ m' ∈ Ioc Y_p s, c_I m'| ≤ E₀ := by
      intro s hs
      obtain ⟨hYps, hsXp⟩ := mem_Icc.mp hs
      let dens_s : ℝ := ((s - Y_p : ℕ) : ℝ) * ((M.totient : ℝ) / (M : ℝ))
      have hdens_s_nn : 0 ≤ dens_s := by dsimp [dens_s]; positivity
      have hdens_s_le : dens_s ≤ ((X_p - Y_p : ℕ) : ℝ) := by
        dsimp [dens_s]
        have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
        have h1 : ((s - Y_p : ℕ) : ℝ) ≤ ((X_p - Y_p : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hsXp Y_p
        have h2 : (M.totient : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast Nat.totient_le M)
        exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans_eq (mul_one _)
      have hfub_s : (∑ m' ∈ Ioc Y_p s, c_I m') =
          -∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                (copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p s : ℝ) := by
        have hdom_s : (∑ m' ∈ Ioc Y_p s, c_I m') =
            -∑ m' ∈ (Ioc Y_p s).filter (fun m' => Nat.Coprime m' M),
              (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
                boundedSqPresieve T ρ' m' * (-muTypeI U V' m') := by
          dsimp [c_I]; rw [sum_filter, ← sum_neg_distrib]
          exact sum_congr rfl fun m' _ => by split_ifs <;> ring
        rw [hdom_s]; congr 1
        have hpt_m : ∀ m' ∈ (Ioc Y_p s).filter (fun m' => Nat.Coprime m' M),
            (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
              boundedSqPresieve T ρ' m' * (-muTypeI U V' m') =
            ∑ r ∈ Icc 1 (T * T), ∑ a₀ ∈ Icc 1 Z₀, ∑ d₀ ∈ Icc 1 (U * V'),
              if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then
                selbergLambda T ρ' r * ((moebius a₀ : ℝ) * gammaUV U V' d₀)
              else 0 := by
          intro m' hm'
          have hm0 : 0 < m' := lt_of_le_of_lt (Nat.zero_le Y_p) (mem_Ioc.mp (mem_filter.mp hm').1).1
          rw [presieve_divisor_expansion hm0 ρ']
          have hset_r : m'.divisors.filter (fun r => r ≤ T * T) =
              (Icc 1 (T * T)).filter (fun r => r ∣ m') := by
            ext r; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
          have hset_d : m'.divisors.filter (fun d₀ => d₀ ≤ U * V') =
              (Icc 1 (U * V')).filter (fun d₀ => d₀ ∣ m') := by
            ext d₀; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
            exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, h.2⟩, h.1.1⟩,
                   fun h => ⟨⟨h.2, hm0.ne'⟩, h.1.2⟩⟩
          unfold muTypeI
          rw [neg_neg, hset_r, hset_d, sum_filter, sum_filter, mul_comm (∑ a₀ ∈ Icc 1 Z₀, _), mul_assoc, sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_mul, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
          simp only [Nat.lcm_dvd_iff]
          by_cases hr : r ∣ m' <;> by_cases ha : a₀ ^ 2 ∣ m' <;> by_cases hd₀ : d₀ ∣ m' <;>
            simp [hr, ha, hd₀]
        rw [sum_congr rfl hpt_m, sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm, mul_sum]; refine sum_congr rfl fun a₀ _ => ?_
        rw [sum_comm, mul_sum, mul_sum]; refine sum_congr rfl fun d₀ _ => ?_
        unfold copLatticeCount
        have hcard_eq : (((Ioc Y_p s).filter
            (fun m' => Nat.ModEq 1 m' M ∧ Nat.Coprime m' M ∧ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m')).card : ℝ) =
            ∑ m' ∈ (Ioc Y_p s).filter (fun m' => Nat.Coprime m' M),
              if Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) ∣ m' then (1 : ℝ) else 0 := by
          rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext m'; simp [Nat.modEq_one]
        rw [hcard_eq, mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun m' _ => by split_ifs <;> ring
      rw [hfub_s]
      let Main_s : ℝ := -dens_s * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
        ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
          ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
            invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))
      have hrem_s : |(-∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
              (copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p s : ℝ)) - Main_s| ≤
          256 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
        dsimp [Main_s]
        have hrew : (-∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                (copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p s : ℝ)) -
            (-dens_s * ∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
              ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                  invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) =
            -∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
              ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                  ((copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p s : ℝ) -
                    dens_s * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))) := by
          simp only [neg_mul, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun r _ => sum_congr rfl fun a₀ _ => sum_congr rfl fun d₀ _ => by ring
        rw [hrew, abs_neg]
        have hd_sum : (∑ d₀ ∈ Icc 1 (U * V'), tau d₀) ≤
            4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hH_UV : H (U * V') ≤ 2 * Real.log (X : ℝ) := (hmono (hUV'_Y.trans hYX)).trans hHX
          have hc := tau_pow_sum 1 (U * V')
          simp only [pow_one] at hc
          calc (∑ d₀ ∈ Icc 1 (U * V'), tau d₀)
              ≤ ((U * V' : ℕ) : ℝ) * (H (U * V')) ^ 2 := hc
            _ ≤ (Y : ℝ) * (2 * Real.log (X : ℝ)) ^ 2 :=
                mul_le_mul (by exact_mod_cast hUV'_Y) (pow_le_pow_left₀ (hpos _) hH_UV 2)
                  (pow_nonneg (hpos _) 2) (Nat.cast_nonneg Y)
            _ = 4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hper_r : ∀ r ∈ Icc 1 (T * T),
            |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                ((copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p s : ℝ) -
                  dens_s * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))))| ≤
            4 * (tau r) ^ 2 * ((Z₀ : ℝ) * (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((exceptional M).card : ℝ))) := by
          intro r hr
          have hr1 := (mem_Icc.mp hr).1
          have hlam := selbergLambda_abs_le_tau_sq T ρ' zero_le_two hρ'_bd hr1
          rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hlam
          rw [abs_mul]; refine mul_le_mul hlam ?_ (abs_nonneg _) (by positivity)
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((exceptional M).card : ℝ))
            fun a₀ ha₀ => ?_).trans ?_
          · have ha₀1 := (mem_Icc.mp ha₀).1
            have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
            rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
            refine (abs_sum_le_sum_abs _ _).trans ?_
            calc (∑ d₀ ∈ Icc 1 (U * V'), |gammaUV U V' d₀ * _|)
                ≤ ∑ d₀ ∈ Icc 1 (U * V'), tau d₀ * ((exceptional M).card : ℝ) := by
                  refine sum_le_sum fun d₀ hd₀ => ?_
                  have hd₀1 := (mem_Icc.mp hd₀).1
                  have hL1 : 1 ≤ Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)) :=
                    Nat.lcm_pos hd₀1 (Nat.lcm_pos hr1 (pow_pos ha₀1 2))
                  have hlat := copLatticeCount_approx hM1 le_rfl hL1 (Nat.coprime_one_left M) hYps
                  have hlat' : |(copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p s : ℝ) -
                      dens_s * invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤ ((exceptional M).card : ℝ) := by
                    unfold invCop; dsimp [dens_s]
                    rw [one_mul, Nat.cast_one, div_one] at hlat
                    simpa only [mul_ite, mul_zero, div_eq_mul_inv] using hlat
                  rw [abs_mul]
                  exact mul_le_mul (gammaUV_abs_le_tau U V' d₀) hlat' (abs_nonneg _) (tau_nonneg d₀)
              _ = (∑ d₀ ∈ Icc 1 (U * V'), tau d₀) * ((exceptional M).card : ℝ) := (sum_mul _ _ _).symm
              _ ≤ 4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((exceptional M).card : ℝ) :=
                  mul_le_mul_of_nonneg_right hd_sum (Nat.cast_nonneg _)
          · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        calc (∑ r ∈ Icc 1 (T * T), _)
            ≤ 4 * (∑ r ∈ Icc 1 (T * T), (tau r) ^ 2) *
                ((Z₀ : ℝ) * (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((exceptional M).card : ℝ))) := by
              refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
          _ ≤ 4 * (16 * ((T * T : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ 4) *
                ((Z₀ : ℝ) * (4 * (Y : ℝ) * (Real.log (X : ℝ)) ^ 2 * ((exceptional M).card : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_tau2 zero_le_four) (by positivity)
          _ = 256 * ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
              push_cast; ring
      have hmain_s : |Main_s| ≤
          8 * (2 : ℝ) ^ 20 * ((X_p - Y_p : ℕ) : ℝ) * ε_plain * (Real.log (X : ℝ)) ^ 21 := by
        dsimp [Main_s]; rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hdens_s_nn]
        have hsum : |∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
            ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
              ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
            8 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 21 := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          have hsum_a2_nn : 0 ≤ ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹ :=
            sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)
          have hper_r : ∀ r ∈ Icc 1 (T * T),
              |selbergLambda T ρ' r * ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                  invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
              (8 * ε_plain * Real.log (X : ℝ)) *
                ((tau r) ^ 4 * (r : ℝ)⁻¹) * (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by
            intro r hr
            obtain ⟨hr1, hrTT⟩ := mem_Icc.mp hr
            by_cases hsfr : Squarefree r
            · have hlam := selbergLambda_abs_le_tau_sq T ρ' zero_le_two hρ'_bd hr1
              rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at hlam
              rw [abs_mul]
              have ha_bd : |∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
                  ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
                    invCop M (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2)))| ≤
                  (2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                    ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹ := by
                rw [mul_sum]
                refine (abs_sum_le_sum_abs _ _).trans
                  (sum_le_sum (g := fun a₀ =>
                    (2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                      ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹)) fun a₀ ha₀ => ?_)
                obtain ⟨ha₀1, ha₀Z⟩ := mem_Icc.mp ha₀
                have hra_nn : 0 ≤ (2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                    ((tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by positivity
                by_cases hsfa : Squarefree a₀
                · let R := Nat.lcm r a₀
                  have hR1 : 1 ≤ R := Nat.lcm_pos hr1 ha₀1
                  have hR_le : R ≤ T * T * Z₀ := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hrTT ha₀Z)
                  have hVU_R :
                      (∀ R₂ ∈ R.divisors, |plainInv (R * M) (V' / R₂)| ≤ ε_plain) ∨
                      (∀ R₁ ∈ R.divisors, |plainInv (R * M) (U / R₁)| ≤ ε_plain) := by
                    rcases hV'_or_U with hV | hU
                    · exact Or.inl (hV R (mem_Icc.mpr ⟨hR1, hR_le⟩))
                    · exact Or.inr (hU R (mem_Icc.mpr ⟨hR1, hR_le⟩))
                  have hg := invCop_gammaUV_bound (M := M) (U := U) (V := V')
                    hl hUX hV'X hr1 ha₀1 hsfr hsfa hε_plain hVU_R
                  have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
                  have htauR2 : (tau R) ^ 2 ≤ (tau r) ^ 2 * (tau a₀) ^ 2 := by
                    have hdiv_sub : R.divisors ⊆ (r * a₀).divisors := fun u hu => by
                      rw [Nat.mem_divisors] at hu ⊢
                      exact ⟨dvd_trans hu.1 (Nat.lcm_dvd_mul r a₀), (Nat.mul_pos hr1 ha₀1).ne'⟩
                    have h1 : tau R ≤ tau r * tau a₀ :=
                      (show tau R ≤ tau (r * a₀) by unfold tau; exact_mod_cast card_le_card hdiv_sub).trans
                        (VaughanDivisors.submul r a₀)
                    exact (pow_le_pow_left₀ (tau_nonneg R) h1 2).trans_eq (mul_pow _ _ 2)
                  rw [div_eq_mul_inv] at hg
                  rw [abs_mul]
                  calc |(moebius a₀ : ℝ)| * _
                      ≤ 1 * (2 * ε_plain * Real.log (X : ℝ) *
                          ((tau r) ^ 2 * (tau a₀) ^ 2) * ((r : ℝ) * (a₀ : ℝ))⁻¹) :=
                        mul_le_mul hmu (hg.trans (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left htauR2 (by positivity)) (by positivity)))
                          (abs_nonneg _) zero_le_one
                    _ = _ := by rw [mul_inv]; ring
                · rw [moebius_eq_zero_of_not_squarefree hsfa, Int.cast_zero, zero_mul, abs_zero]
                  exact hra_nn
              calc |selbergLambda T ρ' r| * _
                  ≤ (4 * (tau r) ^ 2) *
                      ((2 * ε_plain * Real.log (X : ℝ) * (tau r) ^ 2 * (r : ℝ)⁻¹) *
                        ∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) :=
                    mul_le_mul hlam ha_bd (abs_nonneg _) (by positivity)
                _ = _ := by ring
            · rw [selbergLambda_zero_of_not_squarefree T ρ' hρ'_sf hsfr, zero_mul, abs_zero]
              exact mul_nonneg
                (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (tau_nonneg r) 4) (by positivity)))
                hsum_a2_nn
          calc (∑ r ∈ Icc 1 (T * T), _)
              ≤ (8 * ε_plain * Real.log (X : ℝ)) *
                  (∑ r ∈ Icc 1 (T * T), (tau r) ^ 4 * (r : ℝ)⁻¹) *
                  (∑ a₀ ∈ Icc 1 Z₀, (tau a₀) ^ 2 * (a₀ : ℝ)⁻¹) := by
                refine (sum_le_sum hper_r).trans_eq ?_; rw [← sum_mul, ← mul_sum]
            _ ≤ (8 * ε_plain * Real.log (X : ℝ)) *
                  ((2 : ℝ) ^ 16 * (Real.log (X : ℝ)) ^ 16) *
                  ((2 : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr_inv4 (by positivity)) ha_inv2
                  hsum_a2_nn (by positivity)
            _ = 8 * (2 : ℝ) ^ 20 * ε_plain * (Real.log (X : ℝ)) ^ 21 := by ring
        exact (mul_le_mul hdens_s_le hsum (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
      have htri := abs_sub_le
        (-∑ r ∈ Icc 1 (T * T), selbergLambda T ρ' r *
          ∑ a₀ ∈ Icc 1 Z₀, (moebius a₀ : ℝ) *
            ∑ d₀ ∈ Icc 1 (U * V'), gammaUV U V' d₀ *
              (copLatticeCount M 1 (Nat.lcm d₀ (Nat.lcm r (a₀ ^ 2))) Y_p s : ℝ)) Main_s 0
      rw [sub_zero, sub_zero] at htri
      dsimp [E₀]; linarith [htri, hrem_s, hmain_s]
    have hsplit_log :
        (∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' * muTypeI U V' m' *
              (Real.log (p : ℝ) + Real.log (m' : ℝ))) =
        Real.log (p : ℝ) * (∑ m' ∈ Ioc Y_p X_p, c_I m') +
          ∑ m' ∈ Ioc Y_p X_p, c_I m' * Real.log (m' : ℝ) := by
      dsimp [c_I]
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m' _ => by split_ifs <;> ring
    rw [hsplit_log]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp1) (by exact_mod_cast hpX)
    have hb1 : |Real.log (p : ℝ) * ∑ m' ∈ Ioc Y_p X_p, c_I m'| ≤ E₀ * Real.log (X : ℝ) := by
      rw [abs_mul, abs_of_nonneg hlogp_nn]
      exact (mul_le_mul hlogp_le (hpref X_p (mem_Icc.mpr ⟨hYp_Xp, le_rfl⟩))
        (abs_nonneg _) hlog_pos.le).trans_eq (mul_comm _ _)
    have hb2 : |∑ m' ∈ Ioc Y_p X_p, c_I m' * Real.log (m' : ℝ)| ≤ 2 * E₀ * Real.log (X : ℝ) :=
      abel_direct_log_Ioc hYp1 hYp_Xp hXp_X c_I hE₀_nn hpref
    refine (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans ?_)
    dsimp [E₀]; linarith

theorem fiber_high_sqfactor_tail {X X_p Z₀ : ℕ} {C₀ : ℝ}
    (hl : 1 ≤ Real.log (X : ℝ)) (hZ1 : 1 ≤ Z₀) (hZX : Z₀ ≤ X) (hXp_X : X_p ≤ X) (hC₀ : 0 ≤ C₀)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 X_p)
    (F : ℕ → ℝ) (hF : ∀ m' ∈ s, |F m'| ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * (tau m') ^ 4) :
    |∑ m' ∈ s, F m' * ((if Squarefree m' then (1 : ℝ) else 0) -
      ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0)| ≤
      C₀ * (2 : ℝ) ^ 272 * ((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274 := by
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hHX : H X ≤ 2 * Real.log (X : ℝ) := by unfold H; linarith
  have hZ_pos : (0 : ℝ) < Z₀ := by exact_mod_cast hZ1
  have hpt_eq : ∀ m' ∈ s,
      F m' * ((if Squarefree m' then (1 : ℝ) else 0) -
        ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) =
      ∑ a₀ ∈ Icc (Z₀ + 1) X, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) * F m' else 0 := by
    intro m' hm'
    obtain ⟨hm1, hmXp⟩ := mem_Icc.mp (hs hm')
    rw [squarefree_indicator_sum hm1 (hmXp.trans hXp_X)]
    have hsplit : Icc 1 X = Icc 1 Z₀ ∪ Icc (Z₀ + 1) X := by
      ext a; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 Z₀) (Icc (Z₀ + 1) X) := by
      rw [disjoint_left]; intro a h1 h2; rw [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj, add_sub_cancel_left, mul_sum]
    exact sum_congr rfl fun a₀ _ => by split_ifs <;> ring
  rw [sum_congr rfl hpt_eq, sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hper_a : ∀ a₀ ∈ Icc (Z₀ + 1) X,
      |∑ m' ∈ s, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) * F m' else 0| ≤
        C₀ * (2 : ℝ) ^ 16 * (X_p : ℝ) * (Real.log (X : ℝ)) ^ 18 * ((tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2)) := by
    intro a₀ ha₀
    have ha₀_pos : 0 < a₀ := by have := (mem_Icc.mp ha₀).1; omega
    let S_a := s.filter (fun m' => a₀ ^ 2 ∣ m')
    have h1 : |∑ m' ∈ s, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) * F m' else 0| ≤
        ∑ m' ∈ S_a, |F m'| := by
      rw [← sum_filter]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m' _ => ?_)
      have hmu : |(moebius a₀ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hmu
    have hinj : Set.InjOn (fun m' => m' / (a₀ ^ 2)) S_a := by
      intro m₁ h₁ m₂ h₂ heq; dsimp at heq
      rw [← Nat.div_mul_cancel (mem_filter.mp h₁).2, ← Nat.div_mul_cancel (mem_filter.mp h₂).2, heq]
    have h2 : (∑ m' ∈ S_a, |F m'|) ≤
        C₀ * (Real.log (X : ℝ)) ^ 2 * (tau a₀) ^ 8 * ∑ k ∈ Icc 1 (X_p / (a₀ ^ 2)), (tau k) ^ 4 := by
      calc (∑ m' ∈ S_a, |F m'|)
          ≤ ∑ m' ∈ S_a, C₀ * (Real.log (X : ℝ)) ^ 2 * (tau m') ^ 4 :=
            sum_le_sum fun m' hm' => hF m' (mem_filter.mp hm').1
        _ ≤ ∑ m' ∈ S_a, C₀ * (Real.log (X : ℝ)) ^ 2 * (tau a₀) ^ 8 * (tau (m' / (a₀ ^ 2))) ^ 4 := by
            refine sum_le_sum fun m' hm' => ?_
            have hdvd := (mem_filter.mp hm').2
            have hmul : a₀ ^ 2 * (m' / (a₀ ^ 2)) = m' := Nat.mul_div_cancel' hdvd
            have ht1 : tau m' ≤ tau (a₀ ^ 2) * tau (m' / (a₀ ^ 2)) := by
              conv_lhs => rw [← hmul]
              exact VaughanDivisors.submul _ _
            have ht2 : tau (a₀ ^ 2) ≤ (tau a₀) ^ 2 := by rw [sq, sq]; exact VaughanDivisors.submul a₀ a₀
            have ht3 : (tau m') ^ 4 ≤ ((tau a₀) ^ 2 * tau (m' / (a₀ ^ 2))) ^ 4 :=
              pow_le_pow_left₀ (tau_nonneg _) (ht1.trans (mul_le_mul_of_nonneg_right ht2 (tau_nonneg _))) 4
            calc C₀ * (Real.log (X : ℝ)) ^ 2 * (tau m') ^ 4
                ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * ((tau a₀) ^ 2 * tau (m' / (a₀ ^ 2))) ^ 4 :=
                  mul_le_mul_of_nonneg_left ht3 (by positivity)
              _ = _ := by ring
        _ = C₀ * (Real.log (X : ℝ)) ^ 2 * (tau a₀) ^ 8 *
              ∑ k ∈ S_a.image (fun m' => m' / (a₀ ^ 2)), (tau k) ^ 4 := by
            rw [← mul_sum, sum_image (f := fun k => (tau k) ^ 4) hinj]
        _ ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * (tau a₀) ^ 8 * ∑ k ∈ Icc 1 (X_p / (a₀ ^ 2)), (tau k) ^ 4 := by
            refine mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (tau_nonneg _) 4))
              (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg a₀) 8))
            intro k hk; obtain ⟨m', hm', rfl⟩ := mem_image.mp hk
            obtain ⟨hms, hdvd⟩ := mem_filter.mp hm'
            obtain ⟨hm1, hmXp⟩ := mem_Icc.mp (hs hms)
            exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hdvd) (pow_pos ha₀_pos 2),
              Nat.div_le_div_right hmXp⟩
    have hK_le : X_p / (a₀ ^ 2) ≤ X := (Nat.div_le_self _ _).trans hXp_X
    have hH_K : H (X_p / (a₀ ^ 2)) ≤ 2 * Real.log (X : ℝ) := (hmono hK_le).trans hHX
    have hdiv_r : ((X_p / (a₀ ^ 2) : ℕ) : ℝ) ≤ (X_p : ℝ) / ((a₀ : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (a₀ : ℝ) ^ 2)]
      exact_mod_cast Nat.div_mul_le_self X_p (a₀ ^ 2)
    refine h1.trans (h2.trans ?_)
    calc C₀ * (Real.log (X : ℝ)) ^ 2 * (tau a₀) ^ 8 * ∑ k ∈ Icc 1 (X_p / (a₀ ^ 2)), (tau k) ^ 4
        ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * (tau a₀) ^ 8 *
            (((X_p / (a₀ ^ 2) : ℕ) : ℝ) * (H (X_p / (a₀ ^ 2))) ^ 16) :=
          mul_le_mul_of_nonneg_left (tau_pow_sum 4 (X_p / (a₀ ^ 2)))
            (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg a₀) 8))
      _ ≤ C₀ * (Real.log (X : ℝ)) ^ 2 * (tau a₀) ^ 8 *
            (((X_p : ℝ) / ((a₀ : ℝ) ^ 2)) * (2 * Real.log (X : ℝ)) ^ 16) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdiv_r (pow_le_pow_left₀ (hpos _) hH_K 16)
            (pow_nonneg (hpos _) 16) (by positivity))
            (mul_nonneg (by positivity) (pow_nonneg (tau_nonneg a₀) 8))
      _ = C₀ * (2 : ℝ) ^ 16 * (X_p : ℝ) * (Real.log (X : ℝ)) ^ 18 * ((tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2)) := by ring
  refine (sum_le_sum hper_a).trans ?_
  rw [← mul_sum]
  have ha_sum : (∑ a₀ ∈ Icc (Z₀ + 1) X, (tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2)) ≤
      (2 * Real.log (X : ℝ)) ^ 256 / (Z₀ : ℝ) := by
    have hpt_a : ∀ a₀ ∈ Icc (Z₀ + 1) X,
        (tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2) ≤ ((Z₀ : ℝ)⁻¹) * ((tau a₀) ^ 8 * (a₀ : ℝ)⁻¹) := by
      intro a₀ ha₀
      have hge : (Z₀ : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (show Z₀ ≤ a₀ from (Nat.le_succ Z₀).trans (mem_Icc.mp ha₀).1)
      have hinv : (a₀ : ℝ)⁻¹ ≤ (Z₀ : ℝ)⁻¹ := inv_anti₀ hZ_pos hge
      rw [div_eq_mul_inv, sq, mul_inv]
      calc (tau a₀) ^ 8 * ((a₀ : ℝ)⁻¹ * (a₀ : ℝ)⁻¹)
          = ((a₀ : ℝ)⁻¹) * ((tau a₀) ^ 8 * (a₀ : ℝ)⁻¹) := by ring
        _ ≤ ((Z₀ : ℝ)⁻¹) * ((tau a₀) ^ 8 * (a₀ : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hinv (mul_nonneg (pow_nonneg (tau_nonneg a₀) 8) (by positivity))
    refine (sum_le_sum hpt_a).trans ?_
    rw [← mul_sum, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega : 1 ≤ Z₀ + 1) le_rfl)
      (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) 8) (by positivity))).trans
      ((tau_pow_inv_sum 8 X).trans (pow_le_pow_left₀ (hpos X) hHX 256))
  calc C₀ * (2 : ℝ) ^ 16 * (X_p : ℝ) * (Real.log (X : ℝ)) ^ 18 *
          (∑ a₀ ∈ Icc (Z₀ + 1) X, (tau a₀) ^ 8 / ((a₀ : ℝ) ^ 2))
      ≤ C₀ * (2 : ℝ) ^ 16 * (X_p : ℝ) * (Real.log (X : ℝ)) ^ 18 *
          ((2 * Real.log (X : ℝ)) ^ 256 / (Z₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left ha_sum (by positivity)
    _ = C₀ * (2 : ℝ) ^ 272 * ((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274 := by
        field_simp [hZ_pos.ne']; ring

/-- Standalone finite-`X` prime-fiber factorization of `primeFiberCorr X T U V Y ρ p` whenever `U < p`
    and `p ≤ X^(1/2 - η₁)`. -/
theorem prime_fiber_common_factorization
    {X T U V Y Z₀ p : ℕ} {δ η₁ η₀ A : ℝ}
    (h9 : 9 ≤ X) (hl : 1 ≤ Real.log (X : ℝ))
    (hη₁0 : 0 < η₁) (hη₁_q : η₁ ≤ 1 / 4) (hη₀0 : 0 < η₀)
    (hUY : U ≤ Y) (hVY : V ≤ Y)
    (hYr_le : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ)) (hδ0 : 0 < δ)
    (hZ1 : 1 ≤ Z₀) (hZX : Z₀ ≤ X)
    (hZ_lo : root X (η₀ / 8) / 2 ≤ (Z₀ : ℝ))
    (hreta4 : (8 : ℝ) ≤ (X : ℝ) ^ (η₁ / 4))
    (hsh_marg : (Real.log (X : ℝ)) ^ (A + 20) ≤ root X (δ + η₁) / 2)
    (hhi_marg : (Real.log (X : ℝ)) ^ (A + 280) ≤ root X (η₀ / 8) / 2)
    (ρ : ℕ → ℝ) (hρ_bd : ∀ u ∈ Icc 1 T, |ρ u| ≤ 1)
    (hp : p.Prime) (hpndvdX : ¬ (p ∣ X))
    (hUp : U < p) (hp_pow : (p : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁)) :
    let X_p := (X - 1) / p
    let Y_p := max 1 (Y / p)
    let M := p * X
    let ρ' := fiberRho p T ρ
    Y_p ≤ X_p ∧ p ≤ X ∧
    |primeFiberCorr X T U V Y ρ p -
      ∑ m' ∈ (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M),
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' *
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
            (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))| ≤
      (80 * (2 : ℝ) ^ 16 + 20 * (2 : ℝ) ^ 273) * (scale X A / (p : ℝ)) := by
  dsimp only
  have hx1 : 1 ≤ X := by omega
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hY_X1 : Y ≤ X - 1 := by
    have hY_sq : (Y : ℝ) ≤ Real.sqrt X :=
      hYr_le.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    have hY_nsq : Y ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      have hsq := mul_le_mul hY_sq hY_sq (Nat.cast_nonneg Y) (Real.sqrt_nonneg X)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg X)] at hsq; exact_mod_cast hsq
    have hsq3 : 3 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ X)
    have hmul_sq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
    have hY1_X : Y + 1 ≤ X := by nlinarith only [hY_nsq, hsq3, hmul_sq]
    omega
  have hYX : Y ≤ X := hY_X1.trans (Nat.sub_le X 1)
  have hpX : p ≤ X := by
    have : (p : ℝ) ≤ (X : ℝ) :=
      hp_pow.trans ((Real.rpow_le_rpow_of_exponent_le h1X (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  let X_p := (X - 1) / p
  let Y_p := max 1 (Y / p)
  let M := p * X
  let ρ' := fiberRho p T ρ
  have hYp1 : 1 ≤ Y_p := le_max_left 1 _
  have hXp_X : X_p ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le X 1)
  have hXp_le_div : (X_p : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have hm : (X - 1) / p * p ≤ X := (Nat.div_mul_le_self (X - 1) p).trans (Nat.sub_le X 1)
    exact_mod_cast hm
  have hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ 2 := fiberRho_abs_le hp hρ_bd
  have hXp_ge2 : 2 ≤ X_p := by
    have hdiv_ge : (8 : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      calc 8 * (p : ℝ) ≤ (X : ℝ) ^ (η₁ / 4) * (X : ℝ) ^ (1 / 2 - η₁) :=
            mul_le_mul hreta4 hp_pow hp_pos.le (by positivity)
        _ = (X : ℝ) ^ (1 / 2 - 3 * η₁ / 4) :=
            (Real.rpow_add hXp (η₁ / 4) (1 / 2 - η₁)).symm.trans (by congr 1; ring)
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    have hd := Nat.div_add_mod (X - 1) p
    have hm := Nat.mod_lt (X - 1) hp.pos
    have hc : (p : ℝ) * (X_p : ℝ) + (p : ℝ) + 1 > (X : ℝ) := by
      have : p * ((X - 1) / p) + p + 1 > X := by omega
      exact_mod_cast this
    have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    have : (2 : ℝ) ≤ (X_p : ℝ) := by
      have h8p : 8 * (p : ℝ) ≤ (X : ℝ) := (le_div_iff₀ hp_pos).mp hdiv_ge
      nlinarith only [h8p, hc, hp1r]
    exact_mod_cast this
  have hYp_Xp : Y_p ≤ X_p := max_le (by omega) (Nat.div_le_div_right hY_X1)
  refine ⟨hYp_Xp, hpX, ?_⟩
  let F_dom := (Icc 2 X_p).filter (fun m' => Nat.Coprime m' M ∧ Squarefree m')
  have hbij : primeFiberCorr X T U V Y ρ p =
      ∑ m' ∈ F_dom, boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m') := by
    unfold primeFiberCorr
    symm
    refine sum_bij' (fun m' _ => p * m') (fun m _ => m / p) ?_ ?_ ?_ ?_ ?_
    · intro m' hm'; dsimp only
      obtain ⟨hI, hcm, hsf⟩ := mem_filter.mp hm'
      obtain ⟨hm2, hmXp⟩ := mem_Icc.mp hI
      obtain ⟨hcp, hcX⟩ := Nat.coprime_mul_iff_right.mp hcm
      have hpm_X1 : p * m' ≤ X - 1 :=
        (Nat.mul_le_mul_left p hmXp).trans (Nat.mul_div_le (X - 1) p)
      have hpm_ge2 : 2 ≤ p * m' :=
        (show 2 ≤ 2 * 2 by decide).trans (Nat.mul_le_mul hp.two_le hm2)
      have hcpX : Nat.Coprime (p * m') X :=
        Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hpndvdX, hcX⟩
      have hsf_pm : Squarefree (p * m') := (Nat.squarefree_mul hcp.symm).mpr ⟨hp.squarefree, hsf⟩
      have h2pf : 2 ≤ (p * m').primeFactors.card := by
        have hq : m'.minFac.Prime := Nat.minFac_prime (by omega)
        have hqm : m'.minFac ∣ m' := Nat.minFac_dvd m'
        have hne : p ≠ m'.minFac := fun heq =>
          hp.ne_one (Nat.eq_one_of_dvd_one (hcp.gcd_eq_one ▸ Nat.dvd_gcd (heq ▸ hqm) (dvd_refl p)))
        have hpm_ne : p * m' ≠ 0 := (Nat.mul_pos hp.pos (by omega : 0 < m')).ne'
        have hsub : ({p, m'.minFac} : Finset ℕ) ⊆ (p * m').primeFactors := by
          intro r hr
          rcases mem_insert.mp hr with hrp | hr2
          · rw [hrp]
            exact Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p m', hpm_ne⟩
          · rw [mem_singleton.mp hr2]
            exact Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_of_dvd_right hqm p, hpm_ne⟩
        exact (show 2 = ({p, m'.minFac} : Finset ℕ).card by rw [card_pair hne]).trans_le (card_le_card hsub)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpm_ge2, hpm_X1⟩, dvd_mul_right p m', hcpX, hsf_pm, h2pf⟩
    · intro m hm
      obtain ⟨hI, hpm, hcmX, hsf, h2pf⟩ := mem_filter.mp hm
      obtain ⟨hm2, hmX1⟩ := mem_Icc.mp hI
      let m' := m / p
      have hmul : p * m' = m := Nat.mul_div_cancel' hpm
      have hm'_dvd : m' ∣ m := ⟨p, by rw [← hmul, mul_comm]⟩
      have hsf_m' : Squarefree m' := hsf.squarefree_of_dvd hm'_dvd
      have hcp : Nat.Coprime m' p := by
        have hsf_pm : Squarefree (p * m') := by rwa [hmul]
        exact (Nat.coprime_of_squarefree_mul hsf_pm).symm
      have hcX : Nat.Coprime m' X := hcmX.coprime_dvd_left hm'_dvd
      have hm'2 : 2 ≤ m' := by
        by_contra hlt2
        have hm'_le1 : m' ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm'_le1 with h0 | h1
        · rw [h0, mul_zero] at hmul; omega
        · rw [h1, mul_one] at hmul
          rw [← hmul, hp.primeFactors, card_singleton] at h2pf; omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm'2, Nat.div_le_div_right hmX1⟩,
        Nat.coprime_mul_iff_right.mpr ⟨hcp, hcX⟩, hsf_m'⟩
    · intro m' _; exact Nat.mul_div_right m' hp.pos
    · intro m hm; exact Nat.mul_div_cancel' (mem_filter.mp hm).2.1
    · intro _ _; rfl
  rw [hbij]
  let F_sh := F_dom.filter (fun m' => m' ≤ Y_p)
  let F_lg := (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M)
  have hsplit_F : (∑ m' ∈ F_dom, boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m')) =
      (∑ m' ∈ F_sh, boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m')) +
      (∑ m' ∈ F_lg, if Squarefree m' then boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m') else 0) := by
    have h1 : (∑ m' ∈ F_dom, boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m')) =
        (∑ m' ∈ F_sh, boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m')) +
        (∑ m' ∈ F_dom.filter (fun m' => Y_p < m'),
          boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m')) := by
      dsimp [F_sh]; simp only [sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun m' _ => by by_cases h : m' ≤ Y_p <;> simp [h, not_le.mp]
    rw [h1]; congr 1
    have hset : F_dom.filter (fun m' => Y_p < m') = F_lg.filter Squarefree := by
      ext m'; simp only [F_dom, F_lg, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hmXp⟩, hcm, hsf⟩, hgt⟩; exact ⟨⟨⟨hgt, hmXp⟩, hcm⟩, hsf⟩
      · rintro ⟨⟨⟨hgt, hmXp⟩, hcm⟩, hsf⟩
        exact ⟨⟨⟨lt_of_le_of_lt hYp1 hgt, hmXp⟩, hcm, hsf⟩, hgt⟩
    rw [hset]
    conv_lhs => rw [Finset.sum_filter (s := F_lg)]
  rw [hsplit_F]
  let G_core (m' : ℕ) : ℝ :=
    boundedSqPresieve T ρ' m' *
      (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
          Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
        (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))
  have hlg_eq : ∀ m' ∈ F_lg,
      (if Squarefree m' then boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m') else 0) =
      G_core m' * ((if Squarefree m' then (1 : ℝ) else 0) -
        ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) +
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) * G_core m' := by
    intro m' hm'
    obtain ⟨hIo, hcm⟩ := mem_filter.mp hm'
    obtain ⟨hgt, hmXp⟩ := mem_Ioc.mp hIo
    have hm2 : 2 ≤ m' := lt_of_le_of_lt hYp1 hgt
    have hm1 : 1 ≤ m' := by omega
    have hcp : Nat.Coprime m' p := (Nat.coprime_mul_iff_right.mp hcm).1
    have hY_pm : Y < p * m' := by
      have hYp_lt : Y / p + 1 ≤ m' := lt_of_le_of_lt (le_max_right 1 (Y / p)) hgt
      have hpm_le : p * (Y / p + 1) ≤ p * m' := Nat.mul_le_mul_left p hYp_lt
      rw [mul_add, mul_one] at hpm_le
      have hd := Nat.div_add_mod Y p
      have hm := Nat.mod_lt Y hp.pos
      omega
    by_cases hsf : Squarefree m'
    · have hnpp : ¬ IsPrimePow (p * m') := by
        intro hpp
        obtain ⟨q, k, hq, _, hqk⟩ := (isPrimePow_nat_iff (p * m')).mp hpp
        have hp_dvd_qk : p ∣ q ^ k := by rw [hqk]; exact dvd_mul_right p m'
        have hpq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd_qk)).symm
        have hr_pr : m'.minFac.Prime := Nat.minFac_prime (by omega)
        have hr_dvd : m'.minFac ∣ m' := Nat.minFac_dvd m'
        have hr_dvd_qk : m'.minFac ∣ q ^ k := by rw [hqk]; exact dvd_mul_of_dvd_right hr_dvd p
        have hrq : m'.minFac = q :=
          ((hq.dvd_iff_eq hr_pr.ne_one).mp (hr_pr.dvd_of_dvd_pow hr_dvd_qk)).symm
        exact hp.ne_one (Nat.eq_one_of_dvd_one
          (hcp.gcd_eq_one ▸ Nat.dvd_gcd (hpq.trans hrq.symm ▸ hr_dvd) (dvd_refl p)))
      rw [if_pos hsf, if_pos hsf, presieve_prime_mul_eq hp hm1 hcp ρ,
        K_UVY_gt_Y_eq hUY hVY hY_pm, vonMangoldt_eq_zero_iff.mpr hnpp, zero_sub,
        low_prime_mul_split hp hcp, muTypeI_prime_mul_split hp hUp hm1 hcp,
        Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast (show m' ≠ 0 by omega))]
      dsimp [G_core]; ring
    · rw [if_neg hsf, if_neg hsf]; ring
  rw [sum_congr rfl hlg_eq, sum_add_distrib]
  have hdiff_cancel : ∀ a b c : ℝ, (a + (b + c)) - c = a + b := fun _ _ _ => by ring
  dsimp [G_core] at hdiff_cancel ⊢
  have hassoc : (∑ m' ∈ F_lg,
      (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
        (boundedSqPresieve T ρ' m' *
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
            (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ))))) =
      ∑ m' ∈ F_lg,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' *
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
            (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ))) :=
    sum_congr rfl fun _ _ => by ring
  rw [hassoc, hdiff_cancel]
  have hsh_bd : |∑ m' ∈ F_sh, boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m')| ≤
      80 * (2 : ℝ) ^ 16 * (scale X A / (p : ℝ)) := by
    have hsub_Yp : F_sh ⊆ Icc 1 (Y / p) := fun m' hm' => by
      obtain ⟨hfd, hle⟩ := mem_filter.mp hm'
      have hm2 : 2 ≤ m' := (mem_Icc.mp (mem_filter.mp hfd).1).1
      have hYp_eq : Y_p = Y / p := max_eq_right (by dsimp [Y_p] at hle; omega)
      exact mem_Icc.mpr ⟨by omega, hYp_eq ▸ hle⟩
    have hpt_sh : ∀ m' ∈ F_sh,
        |boundedSqPresieve T ρ (p * m') * K_UVY U V Y (p * m')| ≤
          80 * Real.log (X : ℝ) * (tau m') ^ 4 := by
      intro m' hm'
      obtain ⟨hm1, hmYp⟩ := mem_Icc.mp (hsub_Yp hm')
      have hpm1 : 1 ≤ p * m' := Nat.mul_pos hp.pos hm1
      have hpmX : p * m' ≤ X := ((Nat.mul_le_mul_left p hmYp).trans (Nat.mul_div_le Y p)).trans hYX
      have hW_pm : boundedSqPresieve T ρ (p * m') ≤ (tau (p * m')) ^ 2 := by
        unfold boundedSqPresieve
        have hb : |∑ u ∈ (p * m').divisors.filter (fun u => u ≤ T), ρ u| ≤ tau (p * m') := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (1 : ℝ) fun u hu =>
            hρ_bd u (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_one, tau]; exact_mod_cast card_le_card (filter_subset _ _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have hK_pm := K_UVY_abs_le_tau_sq hl hpm1 hpmX (U := U) (V := V) (Y := Y)
      have htau_p : tau p = 2 := by unfold tau; rw [hp.divisors, card_pair hp.ne_one.symm]; norm_num
      have htau_pm : (tau (p * m')) ^ 4 ≤ 16 * (tau m') ^ 4 := by
        have h1 : tau (p * m') ≤ 2 * tau m' := (VaughanDivisors.submul p m').trans_eq (by rw [htau_p])
        exact (pow_le_pow_left₀ (tau_nonneg _) h1 4).trans_eq (by ring)
      have hW_nn : 0 ≤ boundedSqPresieve T ρ (p * m') := sq_nonneg _
      rw [abs_mul, abs_of_nonneg hW_nn]
      calc boundedSqPresieve T ρ (p * m') * |K_UVY U V Y (p * m')|
          ≤ (tau (p * m')) ^ 2 * (5 * (tau (p * m')) ^ 2 * Real.log (X : ℝ)) :=
            mul_le_mul hW_pm hK_pm (abs_nonneg _) (sq_nonneg _)
        _ = 5 * Real.log (X : ℝ) * (tau (p * m')) ^ 4 := by ring
        _ ≤ 5 * Real.log (X : ℝ) * (16 * (tau m') ^ 4) :=
            mul_le_mul_of_nonneg_left htau_pm (by positivity)
        _ = 80 * Real.log (X : ℝ) * (tau m') ^ 4 := by ring
    have hHYp : H (Y / p) ≤ 2 * Real.log (X : ℝ) :=
      (hmono ((Nat.div_le_self Y p).trans hYX)).trans (by unfold H; linarith)
    have hdiv_Yp : ((Y / p : ℕ) : ℝ) ≤ (Y : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self Y p
    have hYp_sc : ((Y : ℝ) / (p : ℝ)) * (Real.log (X : ℝ)) ^ 17 ≤ scale X A / (p : ℝ) := by
      unfold scale
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
      have hp_l : (Real.log (X : ℝ)) ^ 17 * (Real.log (X : ℝ)) ^ A ≤
          (Real.log (X : ℝ)) ^ (A + 20) := by
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 17, ← Real.rpow_add hlog_pos]
        exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
      have hY_e : (Y : ℝ) ≤ (X : ℝ) ^ (1 - (δ + η₁)) :=
        hYr_le.trans (Real.rpow_le_rpow_of_exponent_le h1X (by linarith only [hη₁_q]))
      calc (Y : ℝ) * (Real.log (X : ℝ)) ^ 17 * (Real.log (X : ℝ)) ^ A
          ≤ (X : ℝ) ^ (1 - (δ + η₁)) * ((Real.log (X : ℝ)) ^ 17 * (Real.log (X : ℝ)) ^ A) := by
            have := mul_le_mul_of_nonneg_right hY_e
              (mul_nonneg (pow_nonneg hlog_pos.le 17) (Real.rpow_pos_of_pos hlog_pos A).le)
            linarith
        _ ≤ (X : ℝ) ^ (1 - (δ + η₁)) * (Real.log (X : ℝ)) ^ (A + 20) :=
            mul_le_mul_of_nonneg_left hp_l (by positivity)
        _ ≤ (X : ℝ) ^ (1 - (δ + η₁)) * root X (δ + η₁) :=
            mul_le_mul_of_nonneg_left
              (hsh_marg.trans (div_le_self (by unfold root; positivity) one_le_two)) (by positivity)
        _ = (X : ℝ) := by
            unfold root; rw [← Real.rpow_add hXp, show 1 - (δ + η₁) + (δ + η₁) = 1 by ring, Real.rpow_one]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt_sh).trans ?_)
    rw [← mul_sum]
    calc 80 * Real.log (X : ℝ) * ∑ m' ∈ F_sh, (tau m') ^ 4
        ≤ 80 * Real.log (X : ℝ) * ∑ m' ∈ Icc 1 (Y / p), (tau m') ^ 4 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hsub_Yp (fun _ _ _ => pow_nonneg (tau_nonneg _) 4)) (by positivity)
      _ ≤ 80 * Real.log (X : ℝ) * (((Y / p : ℕ) : ℝ) * (2 * Real.log (X : ℝ)) ^ 16) :=
          mul_le_mul_of_nonneg_left
            ((tau_pow_sum 4 (Y / p)).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hpos _) hHYp 16) (Nat.cast_nonneg _))) (by positivity)
      _ ≤ 80 * (2 : ℝ) ^ 16 * (((Y : ℝ) / (p : ℝ)) * (Real.log (X : ℝ)) ^ 17) := by
          have h17 := mul_le_mul_of_nonneg_right hdiv_Yp (pow_nonneg hlog_pos.le 17)
          rw [mul_pow 2 _ 16]; linarith only [h17]
      _ ≤ 80 * (2 : ℝ) ^ 16 * (scale X A / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hYp_sc (by positivity)
  have hhi_bd :
      |∑ m' ∈ F_lg, (boundedSqPresieve T ρ' m' *
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
            (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))) *
        ((if Squarefree m' then (1 : ℝ) else 0) -
          ∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0)| ≤
      20 * (2 : ℝ) ^ 273 * (scale X A / (p : ℝ)) := by
    have hsub_lg : F_lg ⊆ Icc 1 X_p := fun m' hm' => by
      obtain ⟨hgt, hmXp⟩ := mem_Ioc.mp (mem_filter.mp hm').1
      have hm2 : 2 ≤ m' := lt_of_le_of_lt hYp1 hgt
      exact mem_Icc.mpr ⟨by omega, hmXp⟩
    have hG_bd : ∀ m' ∈ F_lg,
        |boundedSqPresieve T ρ' m' *
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
            (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))| ≤
        20 * (Real.log (X : ℝ)) ^ 2 * (tau m') ^ 4 := by
      intro m' hm'
      obtain ⟨hm1, hmXp⟩ := mem_Icc.mp (hsub_lg hm')
      have hmX : m' ≤ X := hmXp.trans hXp_X
      have hW' : boundedSqPresieve T ρ' m' ≤ 4 * (tau m') ^ 2 := by
        unfold boundedSqPresieve
        have hb : |∑ v ∈ m'.divisors.filter (fun v => v ≤ T), ρ' v| ≤ 2 * tau m' := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_card_nsmul _ _ (2 : ℝ) fun v hv =>
            hρ'_bd v (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩)).trans ?_
          rw [nsmul_eq_mul, mul_comm _ (2 : ℝ), tau]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _)) zero_le_two
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by ring)
      have hlow_any : ∀ W : ℕ, |WeightedPan.low m' W| ≤ (tau m') ^ 2 * Real.log (X : ℝ) := by
        intro W; unfold WeightedPan.low; refine (abs_sum_le_sum_abs _ _).trans ?_
        have heq : (∑ d ∈ Icc 2 W, |if d ∣ m' then weight d else 0|) =
            ∑ d ∈ (Icc 2 W).filter (fun d => d ∣ m'), |weight d| := by
          rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
        rw [heq]
        refine (sum_le_card_nsmul _ _ (Real.log (X : ℝ)) fun d hd =>
          BadModulus.weight_bound (by have := (mem_Icc.mp (mem_filter.mp hd).1).1; omega)
            ((Nat.le_of_dvd hm1 (mem_filter.mp hd).2).trans hmX)).trans ?_
        rw [nsmul_eq_mul]
        have hc : (((Icc 2 W).filter (fun d => d ∣ m')).card : ℝ) ≤ tau m' := by
          rw [tau]; exact Nat.cast_le.mpr (card_le_card fun d hd =>
            Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩)
        have htm1 : (1 : ℝ) ≤ tau m' := by
          unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        exact mul_le_mul_of_nonneg_right (hc.trans (by nlinarith only [htm1])) hlog_pos.le
      have hmu_d1 : |∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0| ≤ (tau m') ^ 2 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h1 : (∑ d₁ ∈ Icc 1 (Y / p), |if d₁ ∣ m' then (moebius d₁ : ℝ) else 0|) ≤
            ∑ _d₁ ∈ (Icc 1 (Y / p)).filter (fun d₁ => d₁ ∣ m'), (1 : ℝ) := by
          rw [sum_filter]; refine sum_le_sum fun d₁ _ => by
            split_ifs
            · exact_mod_cast abs_moebius_le_one
            · simp
        refine h1.trans ?_
        rw [sum_const, nsmul_eq_mul, mul_one]
        have hc : (((Icc 1 (Y / p)).filter (fun d₁ => d₁ ∣ m')).card : ℝ) ≤ tau m' := by
          rw [tau]; exact Nat.cast_le.mpr (card_le_card fun d hd =>
            Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩)
        have htm1 : (1 : ℝ) ≤ tau m' := by
          unfold tau; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        nlinarith only [hc, htm1]
      have hmuI_any : ∀ V' : ℕ, |muTypeI U V' m'| ≤ (tau m') ^ 2 := by
        intro V'; unfold muTypeI; rw [abs_neg]; refine (abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ d ∈ m'.divisors.filter (fun d => d ≤ U * V'), |gammaUV U V' d|)
            ≤ ∑ _d ∈ m'.divisors, tau m' := by
              refine (sum_le_sum fun d hd => ?_).trans
                (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => tau_nonneg m'))
              have hd_div := (mem_filter.mp hd).1
              refine (gammaUV_abs_le_tau U V' d).trans ?_
              unfold tau; refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
              rw [Nat.mem_divisors] at hx hd_div ⊢
              exact ⟨dvd_trans hx.1 hd_div.1, hd_div.2⟩
          _ = (tau m') ^ 2 := by rw [sum_const, nsmul_eq_mul, tau]; ring
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.one_le) (by exact_mod_cast hpX)
      have hlogm_nn : 0 ≤ Real.log (m' : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hlog_pm : Real.log (p : ℝ) + Real.log (m' : ℝ) ≤ Real.log (X : ℝ) := by
        rw [← Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast (show m' ≠ 0 by omega)), ← Nat.cast_mul]
        have hpmX : p * m' ≤ X :=
          (Nat.mul_le_mul_left p hmXp).trans ((Nat.mul_div_le (X - 1) p).trans (Nat.sub_le X 1))
        exact Real.log_le_log (by exact_mod_cast Nat.mul_pos hp.pos hm1) (by exact_mod_cast hpmX)
      have hbr : |-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
            Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
          (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ))| ≤
          5 * (tau m') ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
        have ha1 := abs_add_le
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0))
          ((muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))
        rw [abs_neg] at ha1
        have h3_term :
            |Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0| ≤
              (tau m') ^ 2 * Real.log (X : ℝ) := by
          rw [abs_mul, abs_of_nonneg hlogp_nn]
          exact (mul_le_mul hlogp_le hmu_d1 (abs_nonneg _) hlog_pos.le).trans_eq (mul_comm _ _)
        have ha2 :
            |WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
                Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0| ≤
              3 * (tau m') ^ 2 * Real.log (X : ℝ) := by
          have h12 := (abs_sub (WeightedPan.low m' Y) (WeightedPan.low m' (Y / p))).trans
            (add_le_add (hlow_any Y) (hlow_any (Y / p)))
          have h123 := (abs_add_le (WeightedPan.low m' Y - WeightedPan.low m' (Y / p))
            (Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)).trans
            (add_le_add h12 h3_term)
          linarith only [h123]
        have ha3 : |(muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ))| ≤
            2 * (tau m') ^ 2 * Real.log (X : ℝ) := by
          rw [abs_mul, abs_of_nonneg (add_nonneg hlogp_nn hlogm_nn)]
          exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hmuI_any V) (hmuI_any (V / p))))
            hlog_pm (add_nonneg hlogp_nn hlogm_nn) (by positivity)).trans_eq (by ring)
        have hL12 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hl]
        have htau_L12 : (tau m') ^ 2 * Real.log (X : ℝ) ≤ (tau m') ^ 2 * (Real.log (X : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hL12 (sq_nonneg (tau m'))
        linarith only [ha1, ha2, ha3, htau_L12]
      have hW'_nn : 0 ≤ boundedSqPresieve T ρ' m' := sq_nonneg _
      rw [abs_mul, abs_of_nonneg hW'_nn]
      calc boundedSqPresieve T ρ' m' * _
          ≤ (4 * (tau m') ^ 2) * (5 * (tau m') ^ 2 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul hW' hbr (abs_nonneg _) (mul_nonneg zero_le_four (sq_nonneg _))
        _ = 20 * (Real.log (X : ℝ)) ^ 2 * (tau m') ^ 4 := by ring
    have htail := fiber_high_sqfactor_tail hl hZ1 hZX hXp_X (by norm_num : (0 : ℝ) ≤ 20)
      F_lg hsub_lg _ hG_bd
    refine htail.trans ?_
    have hXpZ_sc : ((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274 ≤ 2 * (scale X A / (p : ℝ)) := by
      have hr_pos : 0 < root X (η₀ / 8) := by unfold root; positivity
      have hZ_pos : (0 : ℝ) < Z₀ := by exact_mod_cast hZ1
      have h1 : (X_p : ℝ) / (Z₀ : ℝ) ≤ 2 * ((X : ℝ) / (p : ℝ)) / root X (η₀ / 8) := by
        rw [div_le_div_iff₀ hZ_pos hr_pos]
        have hmul_z := mul_le_mul hXp_le_div hZ_lo (by positivity) (by positivity)
        linarith only [hmul_z]
      refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg hlog_pos.le 274)).trans ?_
      unfold scale
      rw [div_mul_eq_mul_div, show 2 * ((X : ℝ) / (p : ℝ)) * (Real.log (X : ℝ)) ^ 274 / root X (η₀ / 8) =
          (2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 274 / root X (η₀ / 8)) / (p : ℝ) by ring,
        show 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A / (p : ℝ)) =
          (2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) / (p : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      rw [div_le_div_iff₀ hr_pos (Real.rpow_pos_of_pos hlog_pos A)]
      have hp_l : (Real.log (X : ℝ)) ^ 274 * (Real.log (X : ℝ)) ^ A ≤
          (Real.log (X : ℝ)) ^ (A + 280) := by
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 274, ← Real.rpow_add hlog_pos]
        exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
      calc 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ 274 * (Real.log (X : ℝ)) ^ A
          = 2 * (X : ℝ) * ((Real.log (X : ℝ)) ^ 274 * (Real.log (X : ℝ)) ^ A) := by ring
        _ ≤ 2 * (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 280) :=
            mul_le_mul_of_nonneg_left hp_l (by positivity)
        _ ≤ 2 * (X : ℝ) * (root X (η₀ / 8) / 2) :=
            mul_le_mul_of_nonneg_left hhi_marg (by positivity)
        _ = 2 * (X : ℝ) * root X (η₀ / 8) / 2 := by ring
        _ ≤ 2 * (X : ℝ) * root X (η₀ / 8) := div_le_self (by positivity) one_le_two
    calc 20 * (2 : ℝ) ^ 272 * ((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274
        = 20 * (2 : ℝ) ^ 272 * (((X_p : ℝ) / (Z₀ : ℝ)) * (Real.log (X : ℝ)) ^ 274) := by ring
      _ ≤ 20 * (2 : ℝ) ^ 272 * (2 * (scale X A / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hXpZ_sc (by positivity)
      _ = 20 * (2 : ℝ) ^ 273 * (scale X A / (p : ℝ)) := by ring
  exact (abs_add_le _ _).trans ((add_le_add hsh_bd hhi_bd).trans_eq (by ring))

/-- Unconditional ZFC proof of the prime-fiber divisibility correlation jump of `D_{f_R}(p)` across `p = Y_δ`
    (`Paper 7`, Theorem 1.4(vii), lines 202 and 366):
    - `D_{f_R}(p) ≪_{A, η} X / (p (log X)^A)` throughout `U < p ≤ V X^{-δ - η}` (and throughout
      `U < p ≤ Y_δ X^{-δ - η}` whenever `δ + η ≤ α_U`);
    - `D_{f_R}(p) = -X / p + O_{A, η}(X / (p (log X)^A))` throughout `Y_δ < p ≤ X^{1/2 - η}`. -/
theorem prime_fiber_divisibility_jump_unconditional
    {δ α_U η A : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hα0 : 0 < α_U) (hα1 : α_U < 1 / 2 - 2 * δ)
    (hη0 : 0 < η) (ha : 0 < A) :
    ∃ K_fib : ℝ, 0 < K_fib ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (ρ : ℕ → ℝ) (p : ℕ),
        ρ 1 = 1 →
        (∀ u, ¬ Squarefree u → ρ u = 0) →
        (∀ u ∈ Icc 1 (presieveCut X δ), |ρ u| ≤ 1) →
        p.Prime → ¬ (p ∣ X) →
        let T := presieveCut X δ
        let Y := asymYDeltaSq X δ A
        let U := asymCutU X α_U
        let V := asymCutVSq X δ α_U A
        ((U < p ∧ ((p : ℝ) ≤ (V : ℝ) * (X : ℝ) ^ (-δ - η) ∨
            (δ + η ≤ α_U ∧ (p : ℝ) ≤ (Y : ℝ) * (X : ℝ) ^ (-δ - η)))) →
          |primeFiberCorr X T U V Y ρ p| ≤ K_fib * (scale X A / (p : ℝ))) ∧
        ((Y < p ∧ (p : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η)) →
          |primeFiberCorr X T U V Y ρ p + (X : ℝ) / (p : ℝ)| ≤
            K_fib * (scale X A / (p : ℝ))) := by
  have _ := hδ1
  let η₁ : ℝ := min η (1 / 4)
  have hη₁0 : 0 < η₁ := lt_min hη0 (by norm_num)
  have hη₁_le : η₁ ≤ η := min_le_left _ _
  have hη₁_q : η₁ ≤ 1 / 4 := min_le_right _ _
  let η_R : ℝ := (1 / 2 - 2 * δ - α_U) / 2
  have hηR0 : 0 < η_R := by dsimp [η_R]; linarith
  let η₀ : ℝ := min (η₁ / 2) η_R
  have hη₀ : 0 < η₀ := lt_min (by positivity) hηR0
  have hη₀_le_half : η₀ ≤ 1 / 8 := (min_le_left _ _).trans (by linarith)
  let η_inv : ℝ := min (η₀ / 4) (η₁ / 4)
  have hη_inv : 0 < η_inv := lt_min (by positivity) (by positivity)
  obtain ⟨M_pl, hM_pl, hpl⟩ := Paper7KernelContinuum.plainInv_uniform_any_eta
    (η := η_inv) (A := A + 30) hη_inv (by linarith)
  obtain ⟨M_log, hM_log, hlogI⟩ := Paper7KernelContinuum.logInv_uniform_any_eta
    (η := η_inv) (A := A + 30) hη_inv (by linarith)
  obtain ⟨C_exc, hC_exc, hexc⟩ := Paper7KernelContinuum.exceptional_scaled_pow4
    (η := 4 * η₀) (by positivity)
  let K_fib : ℝ :=
    80 * (2 : ℝ) ^ 16 + 20 * (2 : ℝ) ^ 273 +
      8 * M_log + 60 * (2 : ℝ) ^ 20 * M_pl + 2000 * (C_exc + 1) + 10
  refine ⟨K_fib, by dsimp [K_fib]; positivity, ?_⟩
  have hT_ge2 := ((tendsto_rpow_atTop (show (0 : ℝ) < δ / 2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hU_ge2 := ((tendsto_rpow_atTop hα0).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ))
  have hZ_ge4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₀ / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ))
  have hY_lo : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 / 2 - δ - η_R / 4) ≤ (asymYDeltaSq X δ A : ℝ) := by
    filter_upwards [margin (4 * (A + 450) + 270) (η_R / 4) (by positivity),
      ((tendsto_rpow_atTop (show 0 < 1 / 2 - δ - η_R / 4 by dsimp [η_R]; linarith)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4 : ℝ)),
      absorb A] with X hm hr4 hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith [hxA.2.1]
    have hq : 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) ≤
        (X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      calc 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270)
          ≤ 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * (root X (η_R / 4) / 2) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = (X : ℝ) ^ (1 / 2 - δ) := by
            unfold root
            rw [show 2 * (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * ((X : ℝ) ^ (η_R / 4) / 2) =
                (X : ℝ) ^ (1 / 2 - δ - η_R / 4) * (X : ℝ) ^ (η_R / 4) by ring,
              ← Real.rpow_add hXp]; congr 1; ring
    have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 2 - δ) / (Real.log (X : ℝ)) ^ (4 * (A + 450) + 270))
    have hr4' : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ - η_R / 4) := hr4
    unfold asymYDeltaSq asymYDelta yDeltaGen
    linarith
  have hV_lo : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) ≤ (asymCutVSq X δ α_U A : ℝ) := by
    filter_upwards [hY_lo, hU_ge2,
      ((tendsto_rpow_atTop (show 0 < η_R / 4 by positivity)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ)),
      ((tendsto_rpow_atTop (show 0 < 1 / 2 - δ - α_U - η_R / 2 by dsimp [η_R]; linarith)).comp
        tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ)),
      absorb A] with X hYlo hU2 hr2 hv2 hxA
    have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hU1 : 1 ≤ asymCutU X α_U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
    unfold asymCutVSq asymCutV
    rw [max_eq_right hU1]
    change (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) ≤ ((asymYDeltaSq X δ A / asymCutU X α_U : ℕ) : ℝ)
    have h2 : 2 * (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) * (asymCutU X α_U : ℝ) ≤
        (asymYDeltaSq X δ A : ℝ) := by
      calc 2 * (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) * (asymCutU X α_U : ℝ)
          ≤ (X : ℝ) ^ (η_R / 4) * (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) * (X : ℝ) ^ α_U :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr2 (by positivity))
              (Nat.floor_le (by positivity)) (by positivity) (by positivity)
        _ = (X : ℝ) ^ (1 / 2 - δ - η_R / 4) := by
            rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
        _ ≤ (asymYDeltaSq X δ A : ℝ) := hYlo
    have hdiv := Nat.div_add_mod (asymYDeltaSq X δ A) (asymCutU X α_U)
    have hmod : asymYDeltaSq X δ A % asymCutU X α_U < asymCutU X α_U := Nat.mod_lt _ hU1
    have hv2' : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) := hv2
    have hcast : (asymCutU X α_U : ℝ) * ((asymYDeltaSq X δ A / asymCutU X α_U : ℕ) : ℝ) +
        (asymCutU X α_U : ℝ) > (asymYDeltaSq X δ A : ℝ) := by
      have : asymCutU X α_U * (asymYDeltaSq X δ A / asymCutU X α_U) + asymCutU X α_U >
          asymYDeltaSq X δ A := by omega
      exact_mod_cast this
    have hU_pos : (0 : ℝ) < asymCutU X α_U := by exact_mod_cast hU1
    nlinarith only [h2, hv2', hcast, hU_pos]
  have hr_eta4 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₁ / 4 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (8 : ℝ))
  have hr_eta04 := ((tendsto_rpow_atTop (show (0 : ℝ) < η₀ / 4 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (8 : ℝ))
  filter_upwards [hpl, hlogI, hT_ge2, hU_ge2, hZ_ge4, hY_lo, hV_lo, hr_eta4, hr_eta04,
    margin (A + 20) (δ + η₁) (by positivity),
    margin (A + 280) (η₀ / 8) (by positivity),
    margin (A + 10) (7 * η₁ / 8) (by positivity),
    margin A (1 / 2 : ℝ) (by norm_num),
    absorb A]
    with X hpl_X hlog_X hT2 hU2 hZ4 hYlo hVlo hreta4 hreta04
      hsh_marg hhi_marg hrem_marg h12_marg hxA
      ρ p hρ1 hρ_sf hρ_bd hp hpndvdX
  dsimp only
  obtain ⟨h9, hl, _⟩ := hxA
  have hx1 : 1 ≤ X := by omega
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hXp : (0 : ℝ) < X := by exact_mod_cast hx1
  have h1X : (1 : ℝ) ≤ X := by exact_mod_cast hx1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let T := presieveCut X δ
  let Y := asymYDeltaSq X δ A
  let U := asymCutU X α_U
  let V := asymCutVSq X δ α_U A
  let Z₀ := ⌊root X (η₀ / 8)⌋₊
  let M := p * X
  let ρ' := fiberRho p T ρ
  have hT1 : 1 ≤ T := Nat.le_floor (by dsimp at hT2; norm_num; linarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by dsimp at hU2; norm_num; linarith)
  have hV1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ (V : ℝ) := (Real.one_le_rpow h1X (by dsimp [η_R]; linarith)).trans hVlo
    exact_mod_cast this
  have hZ1 : 1 ≤ Z₀ := Nat.le_floor (by dsimp [root] at hZ4 ⊢; linarith)
  have hZ_lo : root X (η₀ / 8) / 2 ≤ (Z₀ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (root X (η₀ / 8))
    have hr4 : 4 ≤ root X (η₀ / 8) := hZ4
    linarith
  have hUV_Y : U * V ≤ Y := by
    unfold V asymCutVSq asymCutV; rw [max_eq_right hU1]; exact Nat.mul_div_le Y U
  have hU_le_Y : U ≤ Y := (Nat.le_mul_of_pos_right U hV1).trans hUV_Y
  have hV_le_Y : V ≤ Y := (Nat.le_mul_of_pos_left V hU1).trans hUV_Y
  have hYr_le : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) :=
    (Nat.floor_le (by positivity)).trans
      (div_le_self (by positivity) (Real.one_le_rpow hl (by linarith)))
  have hYX : Y ≤ X := by
    have h : (Y : ℝ) ≤ (X : ℝ) :=
      hYr_le.trans ((Real.rpow_le_rpow_of_exponent_le h1X (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hUX : U ≤ X := hU_le_Y.trans hYX
  have hVX : V ≤ X := hV_le_Y.trans hYX
  have hZX : Z₀ ≤ X := by
    have h : (Z₀ : ℝ) ≤ (X : ℝ) :=
      (Nat.floor_le (by unfold root; positivity)).trans
        ((show root X (η₀ / 8) ≤ (X : ℝ) ^ (1 : ℝ) by
            unfold root; exact Real.rpow_le_rpow_of_exponent_le h1X (by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hTTZ_pow : ((T * T * Z₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (δ + η₀ / 8) := by
    push_cast
    have hTT : (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ δ := by
      calc (T : ℝ) * (T : ℝ) ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
              (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ := by rw [← Real.rpow_add hXp]; congr 1; ring
    calc (T : ℝ) * (T : ℝ) * (Z₀ : ℝ) ≤ (X : ℝ) ^ δ * (X : ℝ) ^ (η₀ / 8) :=
          mul_le_mul hTT (Nat.floor_le (by unfold root; positivity)) (by positivity) (by positivity)
      _ = (X : ℝ) ^ (δ + η₀ / 8) := (Real.rpow_add hXp _ _).symm
  have hTTZ_X : T * T * Z₀ ≤ X := by
    have h : ((T * T * Z₀ : ℕ) : ℝ) ≤ (X : ℝ) :=
      hTTZ_pow.trans ((Real.rpow_le_rpow_of_exponent_le h1X
        (by have : η₀ ≤ η_R := min_le_right _ _; dsimp [η_R] at this; linarith)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast h
  have hYTZ_root : root X η_inv ≤ ((Y / (T * T * Z₀) : ℕ) : ℝ) := by
    have hTTZ1 : 1 ≤ T * T * Z₀ := Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1
    have h1 : 2 * root X η_inv * ((T * T * Z₀ : ℕ) : ℝ) ≤ (Y : ℝ) := by
      calc 2 * root X η_inv * ((T * T * Z₀ : ℕ) : ℝ)
          ≤ (X : ℝ) ^ (η₀ / 4) * (X : ℝ) ^ (η₀ / 4) * (X : ℝ) ^ (δ + η₀ / 8) := by
            have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (η₀ / 4) := by dsimp at hreta04; linarith
            have h3 : root X η_inv ≤ (X : ℝ) ^ (η₀ / 4) :=
              Real.rpow_le_rpow_of_exponent_le h1X (min_le_left _ _)
            exact mul_le_mul (mul_le_mul h2 h3 (by unfold root; positivity) (by positivity))
              hTTZ_pow (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ (δ + 5 * η₀ / 8) := by
            rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
        _ ≤ (X : ℝ) ^ (1 / 2 - δ - η_R / 4) :=
            Real.rpow_le_rpow_of_exponent_le h1X (by
              have : η₀ ≤ η_R := min_le_right _ _
              have : 2 * δ + 2 * η_R ≤ 1 / 2 := by dsimp [η_R]; linarith
              linarith)
        _ ≤ (Y : ℝ) := hYlo
    have hdiv := Nat.div_add_mod Y (T * T * Z₀)
    have hmod := Nat.mod_lt Y hTTZ1
    have hcast : ((T * T * Z₀ : ℕ) : ℝ) * ((Y / (T * T * Z₀) : ℕ) : ℝ) + ((T * T * Z₀ : ℕ) : ℝ) > (Y : ℝ) := by
      have : (T * T * Z₀) * (Y / (T * T * Z₀)) + (T * T * Z₀) > Y := by omega
      exact_mod_cast this
    have hr1 : (1 : ℝ) ≤ root X η_inv := Real.one_le_rpow h1X hη_inv.le
    have hpos_d : (0 : ℝ) < ((T * T * Z₀ : ℕ) : ℝ) := by exact_mod_cast hTTZ1
    nlinarith only [h1, hcast, hr1, hpos_d]
  have hYTZ1 : 1 ≤ Y / (T * T * Z₀) := by
    have : (1 : ℝ) ≤ ((Y / (T * T * Z₀) : ℕ) : ℝ) :=
      (Real.one_le_rpow h1X hη_inv.le).trans hYTZ_root
    exact_mod_cast this
  have hVTZ_root : root X η_inv ≤ ((V / (T * T * Z₀) : ℕ) : ℝ) := by
    have hTTZ1 : 1 ≤ T * T * Z₀ := Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1
    have h1 : 2 * root X η_inv * ((T * T * Z₀ : ℕ) : ℝ) ≤ (V : ℝ) := by
      calc 2 * root X η_inv * ((T * T * Z₀ : ℕ) : ℝ)
          ≤ (X : ℝ) ^ (η₀ / 4) * (X : ℝ) ^ (η₀ / 4) * (X : ℝ) ^ (δ + η₀ / 8) := by
            have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (η₀ / 4) := by dsimp at hreta04; linarith
            have h3 : root X η_inv ≤ (X : ℝ) ^ (η₀ / 4) :=
              Real.rpow_le_rpow_of_exponent_le h1X (min_le_left _ _)
            exact mul_le_mul (mul_le_mul h2 h3 (by unfold root; positivity) (by positivity))
              hTTZ_pow (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ (δ + 5 * η₀ / 8) := by
            rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
        _ ≤ (X : ℝ) ^ (1 / 2 - δ - α_U - η_R / 2) :=
            Real.rpow_le_rpow_of_exponent_le h1X (by
              have : η₀ ≤ η_R := min_le_right _ _
              have : 2 * δ + α_U + 2 * η_R = 1 / 2 := by dsimp [η_R]; ring
              linarith)
        _ ≤ (V : ℝ) := hVlo
    have hdiv := Nat.div_add_mod V (T * T * Z₀)
    have hmod := Nat.mod_lt V hTTZ1
    have hcast : ((T * T * Z₀ : ℕ) : ℝ) * ((V / (T * T * Z₀) : ℕ) : ℝ) + ((T * T * Z₀ : ℕ) : ℝ) > (V : ℝ) := by
      have : (T * T * Z₀) * (V / (T * T * Z₀)) + (T * T * Z₀) > V := by omega
      exact_mod_cast this
    have hr1 : (1 : ℝ) ≤ root X η_inv := Real.one_le_rpow h1X hη_inv.le
    have hpos_d : (0 : ℝ) < ((T * T * Z₀ : ℕ) : ℝ) := by exact_mod_cast hTTZ1
    nlinarith only [h1, hcast, hr1, hpos_d]
  have hM1 : 1 ≤ M := Nat.mul_pos hp.pos hx1
  have hρ'_sf : ∀ v, ¬ Squarefree v → ρ' v = 0 := fun v hnsf => fiberRho_not_squarefree hρ_sf hnsf
  have hρ'_bd : ∀ v ∈ Icc 1 T, |ρ' v| ≤ 2 := fiberRho_abs_le hp hρ_bd
  let ε_pl : ℝ := M_pl / (Real.log (X : ℝ)) ^ (A + 33)
  let ε_log : ℝ := M_log / (Real.log (X : ℝ)) ^ (A + 32)
  have hε_pl_nn : 0 ≤ ε_pl := by dsimp [ε_pl]; positivity
  have hε_log_nn : 0 ≤ ε_log := by dsimp [ε_log]; positivity
  let X_p := (X - 1) / p
  let Y_p := max 1 (Y / p)
  have hYp1 : 1 ≤ Y_p := le_max_left 1 _
  have hXp_X : X_p ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le X 1)
  have hXp_le_div : (X_p : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have hm : (X - 1) / p * p ≤ X := (Nat.div_mul_le_self (X - 1) p).trans (Nat.sub_le X 1)
    exact_mod_cast hm
  have herr_scale : ∀ (hp_pow : (p : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁)),
      p ≤ X ∧ M ≤ X ^ 4 ∧
      (∀ R ∈ Icc 1 (T * T * Z₀), R * M ≤ X ^ 4) ∧
      ((exceptional M).card : ℝ) ≤ (C_exc + 1) * (X : ℝ) ^ (η₀ / 8) ∧
      ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 7 ≤
        (C_exc + 1) * (scale X A / (p : ℝ)) ∧
      ((X_p - Y_p : ℕ) : ℝ) * ε_log ≤ M_log * (scale X A / (p : ℝ)) ∧
      ((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 22 ≤ M_pl * (scale X A / (p : ℝ)) := by
    intro hp_pow
    have hpX : p ≤ X := by
      have : (p : ℝ) ≤ (X : ℝ) :=
        hp_pow.trans ((Real.rpow_le_rpow_of_exponent_le h1X (by linarith)).trans_eq (Real.rpow_one _))
      exact_mod_cast this
    have hM_X4 : M ≤ X ^ 4 := by
      dsimp [M]
      calc p * X ≤ X * X := Nat.mul_le_mul_right X hpX
        _ ≤ X * X * (X * X) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hx1 hx1)
        _ = X ^ 4 := by ring
    have hRM_X4 : ∀ R ∈ Icc 1 (T * T * Z₀), R * M ≤ X ^ 4 := fun R hR => by
      dsimp [M]
      calc R * (p * X) ≤ X * (X * X) :=
            Nat.mul_le_mul ((mem_Icc.mp hR).2.trans hTTZ_X) (Nat.mul_le_mul_right X hpX)
        _ ≤ X * (X * X) * X := Nat.le_mul_of_pos_right _ hx1
        _ = X ^ 4 := by ring
    have hexc_M : ((exceptional M).card : ℝ) ≤ (C_exc + 1) * (X : ℝ) ^ (η₀ / 8) := by
      have hc := hexc X M (by omega) hM1 hM_X4
      rw [root, show 4 * η₀ / 32 = η₀ / 8 by ring] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hrem_sc : ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 7 ≤
        (C_exc + 1) * (scale X A / (p : ℝ)) := by
      have hTTZY : ((T * T * Z₀ * Y : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 + η₀ / 8) := by
        calc ((T * T * Z₀ * Y : ℕ) : ℝ) = ((T * T * Z₀ : ℕ) : ℝ) * (Y : ℝ) := by push_cast; ring
          _ ≤ (X : ℝ) ^ (δ + η₀ / 8) * (X : ℝ) ^ (1 / 2 - δ) :=
              mul_le_mul hTTZ_pow hYr_le (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) ^ (1 / 2 + η₀ / 8) := by rw [← Real.rpow_add hXp]; congr 1; ring
      have hprod : ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) ≤
          (C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₁ / 8) := by
        calc ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ)
            ≤ (X : ℝ) ^ (1 / 2 + η₀ / 8) * ((C_exc + 1) * (X : ℝ) ^ (η₀ / 8)) :=
              mul_le_mul hTTZY hexc_M (Nat.cast_nonneg _) (by positivity)
          _ = (C_exc + 1) * ((X : ℝ) ^ (1 / 2 + η₀ / 8) * (X : ℝ) ^ (η₀ / 8)) := by ring
          _ = (C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₀ / 4) := by rw [← Real.rpow_add hXp]; congr 2; ring
          _ ≤ (C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₁ / 8) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le h1X (by have := min_le_left (η₁ / 2) η_R; linarith))
                (by positivity)
      have hpow_p : (X : ℝ) ^ (1 / 2 + η₁ / 8) * (Real.log (X : ℝ)) ^ 7 ≤ scale X A / (p : ℝ) := by
        unfold scale
        rw [le_div_iff₀ hp_pos, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
        have hp_l : (Real.log (X : ℝ)) ^ 7 * (Real.log (X : ℝ)) ^ A ≤
            (Real.log (X : ℝ)) ^ (A + 10) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 7, ← Real.rpow_add hlog_pos]
          exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
        calc (X : ℝ) ^ (1 / 2 + η₁ / 8) * (Real.log (X : ℝ)) ^ 7 * (p : ℝ) * (Real.log (X : ℝ)) ^ A
            ≤ (X : ℝ) ^ (1 / 2 + η₁ / 8) * (X : ℝ) ^ (1 / 2 - η₁) *
                ((Real.log (X : ℝ)) ^ 7 * (Real.log (X : ℝ)) ^ A) := by
              have := mul_le_mul_of_nonneg_left hp_pow
                (mul_nonneg (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 2 + η₁ / 8))
                  (mul_nonneg (pow_nonneg hlog_pos.le 7) (Real.rpow_pos_of_pos hlog_pos A).le))
              linarith
          _ = (X : ℝ) ^ (1 - 7 * η₁ / 8) * ((Real.log (X : ℝ)) ^ 7 * (Real.log (X : ℝ)) ^ A) := by
              rw [← Real.rpow_add hXp]; congr 1; congr 1; ring
          _ ≤ (X : ℝ) ^ (1 - 7 * η₁ / 8) * (Real.log (X : ℝ)) ^ (A + 10) :=
              mul_le_mul_of_nonneg_left hp_l (by positivity)
          _ ≤ (X : ℝ) ^ (1 - 7 * η₁ / 8) * root X (7 * η₁ / 8) :=
              mul_le_mul_of_nonneg_left
                (hrem_marg.trans (div_le_self (by unfold root; positivity) one_le_two)) (by positivity)
          _ = (X : ℝ) := by
              unfold root; rw [← Real.rpow_add hXp, show 1 - 7 * η₁ / 8 + 7 * η₁ / 8 = 1 by ring, Real.rpow_one]
      calc ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 7
          ≤ ((C_exc + 1) * (X : ℝ) ^ (1 / 2 + η₁ / 8)) * (Real.log (X : ℝ)) ^ 7 :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (C_exc + 1) * ((X : ℝ) ^ (1 / 2 + η₁ / 8) * (Real.log (X : ℝ)) ^ 7) := by ring
        _ ≤ (C_exc + 1) * (scale X A / (p : ℝ)) := mul_le_mul_of_nonneg_left hpow_p (by positivity)
    have hXpYp_div : ((X_p - Y_p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) :=
      (by exact_mod_cast Nat.sub_le X_p Y_p : ((X_p - Y_p : ℕ) : ℝ) ≤ (X_p : ℝ)).trans hXp_le_div
    have hLA := Real.rpow_pos_of_pos hlog_pos A
    have hlog_sc : ((X_p - Y_p : ℕ) : ℝ) * ε_log ≤ M_log * (scale X A / (p : ℝ)) := by
      have h1 : ε_log ≤ M_log / (Real.log (X : ℝ)) ^ A := by
        dsimp [ε_log]
        exact div_le_div_of_nonneg_left hM_log hLA
          (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
      calc ((X_p - Y_p : ℕ) : ℝ) * ε_log
          ≤ ((X : ℝ) / (p : ℝ)) * (M_log / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul hXpYp_div h1 hε_log_nn (by positivity)
        _ = M_log * (scale X A / (p : ℝ)) := by unfold scale; ring
    have hpl_sc : ((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 22 ≤ M_pl * (scale X A / (p : ℝ)) := by
      have h1 : ε_pl * (Real.log (X : ℝ)) ^ 22 ≤ M_pl / (Real.log (X : ℝ)) ^ A := by
        dsimp [ε_pl]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _) hLA]
        have hp_l : (Real.log (X : ℝ)) ^ 22 * (Real.log (X : ℝ)) ^ A ≤
            (Real.log (X : ℝ)) ^ (A + 33) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 22, ← Real.rpow_add hlog_pos]
          exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
        calc M_pl * (Real.log (X : ℝ)) ^ 22 * (Real.log (X : ℝ)) ^ A
            = M_pl * ((Real.log (X : ℝ)) ^ 22 * (Real.log (X : ℝ)) ^ A) := by ring
          _ ≤ M_pl * (Real.log (X : ℝ)) ^ (A + 33) := mul_le_mul_of_nonneg_left hp_l hM_pl
      calc ((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 22
          = ((X_p - Y_p : ℕ) : ℝ) * (ε_pl * (Real.log (X : ℝ)) ^ 22) := by ring
        _ ≤ ((X : ℝ) / (p : ℝ)) * (M_pl / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul hXpYp_div h1 (by positivity) (by positivity)
        _ = M_pl * (scale X A / (p : ℝ)) := by unfold scale; ring
    exact ⟨hpX, hM_X4, hRM_X4, hexc_M, hrem_sc, hlog_sc, hpl_sc⟩
  have hscp_nn : 0 ≤ scale X A / (p : ℝ) := by unfold scale; positivity
  refine ⟨?_, ?_⟩
  · -- Clause 1: Lower branch `U < p ≤ V X^{-δ - η}` (or `δ + η ≤ α_U ∧ p ≤ Y X^{-δ - η}`)
    rintro ⟨hUp, hdisj⟩
    have hp_Y_eta : (p : ℝ) ≤ (Y : ℝ) * (X : ℝ) ^ (-δ - η₁) := by
      have hpow_le : (X : ℝ) ^ (-δ - η) ≤ (X : ℝ) ^ (-δ - η₁) :=
        Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
      rcases hdisj with hV_p | ⟨_, hY_p⟩
      · exact hV_p.trans (mul_le_mul (by exact_mod_cast hV_le_Y) hpow_le (by positivity) (Nat.cast_nonneg Y))
      · exact hY_p.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg Y))
    have hp_pow : (p : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁) := by
      calc (p : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) * (X : ℝ) ^ (-δ - η₁) :=
            hp_Y_eta.trans (mul_le_mul_of_nonneg_right hYr_le (by positivity))
        _ = (X : ℝ) ^ (1 / 2 - 2 * δ - η₁) := by
            rw [← Real.rpow_add hXp]; congr 1; ring
        _ ≤ (X : ℝ) ^ (1 / 2 - η₁) := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
    obtain ⟨hYp_Xp, hpX, hcore_diff⟩ := prime_fiber_common_factorization
      h9 hl hη₁0 hη₁_q hη₀ hU_le_Y hV_le_Y hYr_le hδ0 hZ1 hZX hZ_lo hreta4 hsh_marg hhi_marg
      ρ hρ_bd hp hpndvdX hUp hp_pow
    obtain ⟨_, hM_X4, hRM_X4, _, hrem_sc, hlog_sc, hpl_sc⟩ := herr_scale hp_pow
    have hYpTZ_root : root X η_inv ≤ (((Y / p) / (T * T * Z₀) : ℕ) : ℝ) := by
      have hTTZ1 : 1 ≤ T * T * Z₀ := Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1
      have hpTTZ1 : 1 ≤ p * (T * T * Z₀) := Nat.mul_pos hp.pos hTTZ1
      have hdiv_eq : (Y / p) / (T * T * Z₀) = Y / (p * (T * T * Z₀)) := Nat.div_div_eq_div_mul Y p _
      rw [hdiv_eq]
      have h2 : 2 * root X η_inv * ((p * (T * T * Z₀) : ℕ) : ℝ) ≤ (Y : ℝ) := by
        push_cast
        have h2r : (2 : ℝ) ≤ (X : ℝ) ^ (η₁ / 4) := by dsimp at hreta4; linarith
        have hri : root X η_inv ≤ (X : ℝ) ^ (η₁ / 4) :=
          Real.rpow_le_rpow_of_exponent_le h1X (min_le_right _ _)
        have hTTZ_e1 : ((T : ℝ) * (T : ℝ) * (Z₀ : ℝ)) ≤ (X : ℝ) ^ (δ + η₁ / 16) := by
          have hc : ((T * T * Z₀ : ℕ) : ℝ) = (T : ℝ) * (T : ℝ) * (Z₀ : ℝ) := by push_cast; rfl
          rw [← hc]
          exact hTTZ_pow.trans (Real.rpow_le_rpow_of_exponent_le h1X
            (by have := min_le_left (η₁ / 2) η_R; linarith))
        calc 2 * root X η_inv * ((p : ℝ) * ((T : ℝ) * (T : ℝ) * (Z₀ : ℝ)))
            ≤ ((X : ℝ) ^ (η₁ / 4) * (X : ℝ) ^ (η₁ / 4)) *
                (((Y : ℝ) * (X : ℝ) ^ (-δ - η₁)) * (X : ℝ) ^ (δ + η₁ / 16)) :=
              mul_le_mul (mul_le_mul h2r hri (by unfold root; positivity) (by positivity))
                (mul_le_mul hp_Y_eta hTTZ_e1 (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = (Y : ℝ) * ((X : ℝ) ^ (η₁ / 4) * (X : ℝ) ^ (η₁ / 4) *
                (X : ℝ) ^ (-δ - η₁) * (X : ℝ) ^ (δ + η₁ / 16)) := by ring
          _ = (Y : ℝ) * (X : ℝ) ^ (-7 * η₁ / 16) := by
              congr 1; rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
          _ ≤ (Y : ℝ) * (X : ℝ) ^ (0 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1X (by linarith)) (Nat.cast_nonneg Y)
          _ = (Y : ℝ) := by rw [Real.rpow_zero, mul_one]
      have hd := Nat.div_add_mod Y (p * (T * T * Z₀))
      have hm := Nat.mod_lt Y hpTTZ1
      have hcast : ((p * (T * T * Z₀) : ℕ) : ℝ) * ((Y / (p * (T * T * Z₀)) : ℕ) : ℝ) +
          ((p * (T * T * Z₀) : ℕ) : ℝ) > (Y : ℝ) := by
        have : (p * (T * T * Z₀)) * (Y / (p * (T * T * Z₀))) + (p * (T * T * Z₀)) > Y := by omega
        exact_mod_cast this
      have hr1 : (1 : ℝ) ≤ root X η_inv := Real.one_le_rpow h1X hη_inv.le
      have hpos_d : (0 : ℝ) < ((p * (T * T * Z₀) : ℕ) : ℝ) := by exact_mod_cast hpTTZ1
      nlinarith only [h2, hcast, hr1, hpos_d]
    have hYpTZ1 : 1 ≤ (Y / p) / (T * T * Z₀) := by
      have : (1 : ℝ) ≤ (((Y / p) / (T * T * Z₀) : ℕ) : ℝ) :=
        (Real.one_le_rpow h1X hη_inv.le).trans hYpTZ_root
      exact_mod_cast this
    have hlow_Y := sieved_low_coprime_approx hl hM1 hT1 hZ1 hTTZ_X hYX hYTZ1 hYp_Xp
      ρ' hρ'_sf hρ'_bd hε_log_nn hε_pl_nn
      (by
        have hY_rt : root X η_inv ≤ (Y : ℝ) :=
          hYTZ_root.trans (by exact_mod_cast Nat.div_le_self Y _)
        simpa only [ε_log, show (A + 30) + 2 = A + 32 by ring] using
          hlog_X M Y hM1 hM_X4 hY_rt hYX)
      (fun R hR u hu => by
        obtain ⟨hR2, hR_hi⟩ := mem_Icc.mp hR
        have hYR_root : root X η_inv ≤ (u : ℝ) :=
          hYTZ_root.trans (by exact_mod_cast (Nat.div_le_div_left hR_hi (by omega)).trans (mem_Icc.mp hu).1)
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) u (Nat.mul_pos (by omega) hM1) (hRM_X4 R (mem_Icc.mpr ⟨by omega, hR_hi⟩))
            hYR_root ((mem_Icc.mp hu).2.trans hYX))
    have hlow_Yp := sieved_low_coprime_approx hl hM1 hT1 hZ1 hTTZ_X ((Nat.div_le_self Y p).trans hYX)
      hYpTZ1 hYp_Xp ρ' hρ'_sf hρ'_bd hε_log_nn hε_pl_nn
      (by
        have hYp_rt : root X η_inv ≤ ((Y / p : ℕ) : ℝ) :=
          hYpTZ_root.trans (by exact_mod_cast Nat.div_le_self (Y / p) _)
        have hYp_X : Y / p ≤ X := (Nat.div_le_self Y p).trans hYX
        simpa only [ε_log, show (A + 30) + 2 = A + 32 by ring] using
          hlog_X M (Y / p) hM1 hM_X4 hYp_rt hYp_X)
      (fun R hR u hu => by
        obtain ⟨hR2, hR_hi⟩ := mem_Icc.mp hR
        have hu_root : root X η_inv ≤ (u : ℝ) :=
          hYpTZ_root.trans (by exact_mod_cast (Nat.div_le_div_left hR_hi (by omega)).trans (mem_Icc.mp hu).1)
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) u (Nat.mul_pos (by omega) hM1) (hRM_X4 R (mem_Icc.mpr ⟨by omega, hR_hi⟩))
            hu_root ((mem_Icc.mp hu).2.trans ((Nat.div_le_self Y p).trans hYX)))
    have hmoeb_Yp := sieved_moebius_coprime_bound hl hM1 hT1 hZ1 hTTZ_X hYp_Xp ρ' hρ'_sf hρ'_bd hε_pl_nn
      (fun R hR R₁ hR₁ => by
        obtain ⟨hR1, hR_hi⟩ := mem_Icc.mp hR
        have hR₁_le : R₁ ≤ T * T * Z₀ := (Nat.le_of_dvd hR1 (Nat.mem_divisors.mp hR₁).1).trans hR_hi
        have hu_root : root X η_inv ≤ (((Y / p) / R₁ : ℕ) : ℝ) :=
          hYpTZ_root.trans (by exact_mod_cast Nat.div_le_div_left hR₁_le (Nat.pos_of_mem_divisors hR₁))
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) ((Y / p) / R₁) (Nat.mul_pos hR1 hM1) (hRM_X4 R hR) hu_root
            ((Nat.div_le_self _ _).trans ((Nat.div_le_self Y p).trans hYX)))
    have hmuI_V := sieved_muTypeI_coprime_bound hl hM1 hT1 hZ1 hTTZ_X hUX hVX hYX hUV_Y
      hp.one_le hpX hYp1 hYp_Xp hXp_X ρ' hρ'_sf hρ'_bd hε_pl_nn
      (Or.inl fun R hR R₂ hR₂ => by
        obtain ⟨hR1, hR_hi⟩ := mem_Icc.mp hR
        have hR₂_le : R₂ ≤ T * T * Z₀ := (Nat.le_of_dvd hR1 (Nat.mem_divisors.mp hR₂).1).trans hR_hi
        have hu_root : root X η_inv ≤ ((V / R₂ : ℕ) : ℝ) :=
          hVTZ_root.trans (by exact_mod_cast Nat.div_le_div_left hR₂_le (Nat.pos_of_mem_divisors hR₂))
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) (V / R₂) (Nat.mul_pos hR1 hM1) (hRM_X4 R hR) hu_root
            ((Nat.div_le_self V R₂).trans hVX))
    have hVU_Vp :
        (∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₂ ∈ R.divisors, |plainInv (R * M) ((V / p) / R₂)| ≤ ε_pl) ∨
        (∀ R ∈ Icc 1 (T * T * Z₀), ∀ R₁ ∈ R.divisors, |plainInv (R * M) (U / R₁)| ≤ ε_pl) := by
      have hpow_le : (X : ℝ) ^ (-δ - η) ≤ (X : ℝ) ^ (-δ - η₁) :=
        Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
      rcases hdisj with hV_p | ⟨hα_ge, _⟩
      · left
        have hp_V_eta : (p : ℝ) ≤ (V : ℝ) * (X : ℝ) ^ (-δ - η₁) :=
          hV_p.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg V))
        have hVpTZ_root : root X η_inv ≤ (((V / p) / (T * T * Z₀) : ℕ) : ℝ) := by
          have hTTZ1 : 1 ≤ T * T * Z₀ := Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1
          have hpTTZ1 : 1 ≤ p * (T * T * Z₀) := Nat.mul_pos hp.pos hTTZ1
          rw [Nat.div_div_eq_div_mul V p _]
          have h2 : 2 * root X η_inv * ((p * (T * T * Z₀) : ℕ) : ℝ) ≤ (V : ℝ) := by
            push_cast
            have h2r : (2 : ℝ) ≤ (X : ℝ) ^ (η₁ / 4) := by dsimp at hreta4; linarith
            have hri : root X η_inv ≤ (X : ℝ) ^ (η₁ / 4) :=
              Real.rpow_le_rpow_of_exponent_le h1X (min_le_right _ _)
            have hTTZ_e1 : ((T : ℝ) * (T : ℝ) * (Z₀ : ℝ)) ≤ (X : ℝ) ^ (δ + η₁ / 16) := by
              have hc : ((T * T * Z₀ : ℕ) : ℝ) = (T : ℝ) * (T : ℝ) * (Z₀ : ℝ) := by push_cast; rfl
              rw [← hc]
              exact hTTZ_pow.trans (Real.rpow_le_rpow_of_exponent_le h1X
                (by have := min_le_left (η₁ / 2) η_R; linarith))
            calc 2 * root X η_inv * ((p : ℝ) * ((T : ℝ) * (T : ℝ) * (Z₀ : ℝ)))
                ≤ ((X : ℝ) ^ (η₁ / 4) * (X : ℝ) ^ (η₁ / 4)) *
                    (((V : ℝ) * (X : ℝ) ^ (-δ - η₁)) * (X : ℝ) ^ (δ + η₁ / 16)) :=
                  mul_le_mul (mul_le_mul h2r hri (by unfold root; positivity) (by positivity))
                    (mul_le_mul hp_V_eta hTTZ_e1 (by positivity) (by positivity))
                    (by positivity) (by positivity)
              _ = (V : ℝ) * ((X : ℝ) ^ (η₁ / 4) * (X : ℝ) ^ (η₁ / 4) *
                    (X : ℝ) ^ (-δ - η₁) * (X : ℝ) ^ (δ + η₁ / 16)) := by ring
              _ = (V : ℝ) * (X : ℝ) ^ (-7 * η₁ / 16) := by
                  congr 1; rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
              _ ≤ (V : ℝ) * (X : ℝ) ^ (0 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1X (by linarith)) (Nat.cast_nonneg V)
              _ = (V : ℝ) := by rw [Real.rpow_zero, mul_one]
          have hd := Nat.div_add_mod V (p * (T * T * Z₀))
          have hm := Nat.mod_lt V hpTTZ1
          have hcast : ((p * (T * T * Z₀) : ℕ) : ℝ) * ((V / (p * (T * T * Z₀)) : ℕ) : ℝ) +
              ((p * (T * T * Z₀) : ℕ) : ℝ) > (V : ℝ) := by
            have : (p * (T * T * Z₀)) * (V / (p * (T * T * Z₀))) + (p * (T * T * Z₀)) > V := by omega
            exact_mod_cast this
          have hr1 : (1 : ℝ) ≤ root X η_inv := Real.one_le_rpow h1X hη_inv.le
          have hpos_d : (0 : ℝ) < ((p * (T * T * Z₀) : ℕ) : ℝ) := by exact_mod_cast hpTTZ1
          nlinarith only [h2, hcast, hr1, hpos_d]
        intro R hR R₂ hR₂
        obtain ⟨hR1, hR_hi⟩ := mem_Icc.mp hR
        have hR₂_le : R₂ ≤ T * T * Z₀ := (Nat.le_of_dvd hR1 (Nat.mem_divisors.mp hR₂).1).trans hR_hi
        have hu_root : root X η_inv ≤ (((V / p) / R₂ : ℕ) : ℝ) :=
          hVpTZ_root.trans (by exact_mod_cast Nat.div_le_div_left hR₂_le (Nat.pos_of_mem_divisors hR₂))
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) ((V / p) / R₂) (Nat.mul_pos hR1 hM1) (hRM_X4 R hR) hu_root
            ((Nat.div_le_self _ _).trans ((Nat.div_le_self V p).trans hVX))
      · right
        have hUTZ_root : root X η_inv ≤ ((U / (T * T * Z₀) : ℕ) : ℝ) := by
          have hTTZ1 : 1 ≤ T * T * Z₀ := Nat.mul_pos (Nat.mul_pos hT1 hT1) hZ1
          have hU_lo : (X : ℝ) ^ α_U / 2 ≤ (U : ℝ) := by
            have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ α_U)
            have : (2 : ℝ) ≤ (X : ℝ) ^ α_U := hU2
            unfold U asymCutU; linarith
          have h2 : 2 * root X η_inv * ((T * T * Z₀ : ℕ) : ℝ) ≤ (U : ℝ) := by
            have h4r : (4 : ℝ) ≤ (X : ℝ) ^ (η₁ / 4) := by dsimp at hreta4; linarith
            have hri : root X η_inv ≤ (X : ℝ) ^ (η₁ / 4) :=
              Real.rpow_le_rpow_of_exponent_le h1X (min_le_right _ _)
            have hTTZ_e1 : ((T * T * Z₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (δ + η₁ / 16) :=
              hTTZ_pow.trans (Real.rpow_le_rpow_of_exponent_le h1X
                (by have := min_le_left (η₁ / 2) η_R; linarith))
            have hmul4 : 4 * root X η_inv * ((T * T * Z₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ α_U := by
              calc 4 * root X η_inv * ((T * T * Z₀ : ℕ) : ℝ)
                  ≤ (X : ℝ) ^ (η₁ / 4) * (X : ℝ) ^ (η₁ / 4) * (X : ℝ) ^ (δ + η₁ / 16) :=
                    mul_le_mul (mul_le_mul h4r hri (by unfold root; positivity) (by positivity))
                      hTTZ_e1 (Nat.cast_nonneg _) (by positivity)
                _ = (X : ℝ) ^ (δ + 9 * η₁ / 16) := by
                    rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; congr 1; ring
                _ ≤ (X : ℝ) ^ α_U := Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
            linarith
          have hd := Nat.div_add_mod U (T * T * Z₀)
          have hm := Nat.mod_lt U hTTZ1
          have hcast : ((T * T * Z₀ : ℕ) : ℝ) * ((U / (T * T * Z₀) : ℕ) : ℝ) +
              ((T * T * Z₀ : ℕ) : ℝ) > (U : ℝ) := by
            have : (T * T * Z₀) * (U / (T * T * Z₀)) + (T * T * Z₀) > U := by omega
            exact_mod_cast this
          have hr1 : (1 : ℝ) ≤ root X η_inv := Real.one_le_rpow h1X hη_inv.le
          have hpos_d : (0 : ℝ) < ((T * T * Z₀ : ℕ) : ℝ) := by exact_mod_cast hTTZ1
          nlinarith only [h2, hcast, hr1, hpos_d]
        intro R hR R₁ hR₁
        obtain ⟨hR1, hR_hi⟩ := mem_Icc.mp hR
        have hR₁_le : R₁ ≤ T * T * Z₀ := (Nat.le_of_dvd hR1 (Nat.mem_divisors.mp hR₁).1).trans hR_hi
        have hu_root : root X η_inv ≤ ((U / R₁ : ℕ) : ℝ) :=
          hUTZ_root.trans (by exact_mod_cast Nat.div_le_div_left hR₁_le (Nat.pos_of_mem_divisors hR₁))
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) (U / R₁) (Nat.mul_pos hR1 hM1) (hRM_X4 R hR) hu_root
            ((Nat.div_le_self U R₁).trans hUX)
    have hmuI_Vp := sieved_muTypeI_coprime_bound hl hM1 hT1 hZ1 hTTZ_X hUX
      ((Nat.div_le_self V p).trans hVX) hYX
      ((Nat.mul_le_mul_left U (Nat.div_le_self V p)).trans hUV_Y)
      hp.one_le hpX hYp1 hYp_Xp hXp_X ρ' hρ'_sf hρ'_bd hε_pl_nn hVU_Vp
    let S_dom := (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M)
    have hlin_split :
        (∑ m' ∈ S_dom,
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' *
            (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
                Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
              (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))) =
        -((∑ m' ∈ S_dom,
            (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
              boundedSqPresieve T ρ' m' * WeightedPan.low m' Y) -
          (ρ' 1) ^ 2 * ((X_p - Y_p : ℕ) : ℝ)) +
        ((∑ m' ∈ S_dom,
            (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
              boundedSqPresieve T ρ' m' * WeightedPan.low m' (Y / p)) -
          (ρ' 1) ^ 2 * ((X_p - Y_p : ℕ) : ℝ)) -
        Real.log (p : ℝ) * (∑ m' ∈ S_dom,
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' *
              (∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)) +
        (∑ m' ∈ S_dom,
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' * muTypeI U V m' *
              (Real.log (p : ℝ) + Real.log (m' : ℝ))) -
        (∑ m' ∈ S_dom,
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' * muTypeI U (V / p) m' *
              (Real.log (p : ℝ) + Real.log (m' : ℝ))) := by
      rw [mul_sum]
      have h1 : ∀ a b c d e m₀ : ℝ, -(a - m₀) + (b - m₀) - c + d - e = -a + b - c + d - e :=
        fun _ _ _ _ _ _ => by ring
      rw [h1, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun m' _ => by ring
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp.one_le) (by exact_mod_cast hpX)
    have hmoeb_log : |Real.log (p : ℝ) * ∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' *
            (∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0)| ≤
        4 * (2 : ℝ) ^ 10 * M_pl * (scale X A / (p : ℝ)) +
        64 * (C_exc + 1) * (scale X A / (p : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hlogp_nn]
      have hm1 := mul_le_mul hlogp_le hmoeb_Yp (abs_nonneg _) hlog_pos.le
      have hL11_22 : (Real.log (X : ℝ)) ^ 11 ≤ (Real.log (X : ℝ)) ^ 22 :=
        pow_le_pow_right₀ hl (by decide)
      have hL5_7 : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 7 :=
        pow_le_pow_right₀ hl (by decide)
      have hW_Y : ((T * T * Z₀ * (Y / p) : ℕ) : ℝ) ≤ ((T * T * Z₀ * Y : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left _ (Nat.div_le_self Y p)
      have ha : ((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 11 ≤ M_pl * (scale X A / (p : ℝ)) :=
        (mul_le_mul_of_nonneg_left hL11_22 (by positivity)).trans hpl_sc
      have hb : ((T * T * Z₀ * (Y / p) : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5 ≤
          (C_exc + 1) * (scale X A / (p : ℝ)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_right hW_Y (Nat.cast_nonneg _)) hL5_7
          (by positivity) (by positivity)).trans hrem_sc
      have hexpand_rhs : Real.log (X : ℝ) *
          (4 * (2 : ℝ) ^ 10 * ((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 10 +
            64 * ((T * T * Z₀ * (Y / p) : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 4) =
          4 * (2 : ℝ) ^ 10 * (((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 11) +
          64 * (((T * T * Z₀ * (Y / p) : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5) := by ring
      rw [hexpand_rhs] at hm1
      linarith only [hm1, ha, hb]
    have hL11_22 : (Real.log (X : ℝ)) ^ 11 ≤ (Real.log (X : ℝ)) ^ 22 := pow_le_pow_right₀ hl (by decide)
    have hL5_7 : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 7 := pow_le_pow_right₀ hl (by decide)
    have hpl11_sc : ((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 11 ≤ M_pl * (scale X A / (p : ℝ)) :=
      (mul_le_mul_of_nonneg_left hL11_22 (by positivity)).trans hpl_sc
    have hrem5_Y : ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5 ≤
        (C_exc + 1) * (scale X A / (p : ℝ)) :=
      (mul_le_mul_of_nonneg_left hL5_7 (by positivity)).trans hrem_sc
    have hrem5_Yp : ((T * T * Z₀ * (Y / p) : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5 ≤
        (C_exc + 1) * (scale X A / (p : ℝ)) := by
      have hW_Y : ((T * T * Z₀ * (Y / p) : ℕ) : ℝ) ≤ ((T * T * Z₀ * Y : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left _ (Nat.div_le_self Y p)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW_Y (Nat.cast_nonneg _))
        (by positivity)).trans hrem5_Y
    have hlow_Y_sc : |(∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * WeightedPan.low m' Y) -
        (ρ' 1) ^ 2 * ((X_p - Y_p : ℕ) : ℝ)| ≤
        (4 * M_log + 12 * (2 : ℝ) ^ 10 * M_pl + 64 * (C_exc + 1)) * (scale X A / (p : ℝ)) := by
      refine hlow_Y.trans ?_
      linarith only [hlog_sc, hpl11_sc, hrem5_Y]
    have hlow_Yp_sc : |(∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * WeightedPan.low m' (Y / p)) -
        (ρ' 1) ^ 2 * ((X_p - Y_p : ℕ) : ℝ)| ≤
        (4 * M_log + 12 * (2 : ℝ) ^ 10 * M_pl + 64 * (C_exc + 1)) * (scale X A / (p : ℝ)) := by
      refine hlow_Yp.trans ?_
      linarith only [hlog_sc, hpl11_sc, hrem5_Yp]
    have hmuI_V_sc : |∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * muTypeI U V m' *
            (Real.log (p : ℝ) + Real.log (m' : ℝ))| ≤
        (24 * (2 : ℝ) ^ 20 * M_pl + 768 * (C_exc + 1)) * (scale X A / (p : ℝ)) :=
      hmuI_V.trans (by linarith only [hpl_sc, hrem_sc])
    have hmuI_Vp_sc : |∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * muTypeI U (V / p) m' *
            (Real.log (p : ℝ) + Real.log (m' : ℝ))| ≤
        (24 * (2 : ℝ) ^ 20 * M_pl + 768 * (C_exc + 1)) * (scale X A / (p : ℝ)) :=
      hmuI_Vp.trans (by linarith only [hpl_sc, hrem_sc])
    have h2_10_20 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 20 := by norm_num
    have h2_10_pl : (2 : ℝ) ^ 10 * (M_pl * (scale X A / (p : ℝ))) ≤
        (2 : ℝ) ^ 20 * (M_pl * (scale X A / (p : ℝ))) :=
      mul_le_mul_of_nonneg_right h2_10_20 (mul_nonneg hM_pl hscp_nn)
    have hM_log_nn : 0 ≤ M_log * (scale X A / (p : ℝ)) := mul_nonneg hM_log hscp_nn
    have hM_pl_nn : 0 ≤ M_pl * (scale X A / (p : ℝ)) := mul_nonneg hM_pl hscp_nn
    have hC_exc_nn : 0 ≤ (C_exc + 1) * (scale X A / (p : ℝ)) :=
      mul_nonneg (by linarith only [hC_exc]) hscp_nn
    change |primeFiberCorr X T U V Y ρ p -
      ∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' *
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
            (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))| ≤ _ at hcore_diff
    rw [hlin_split] at hcore_diff
    rw [abs_le] at hcore_diff hlow_Y_sc hlow_Yp_sc hmoeb_log hmuI_V_sc hmuI_Vp_sc ⊢
    dsimp [K_fib]
    constructor <;> linarith only [hcore_diff, hlow_Y_sc, hlow_Yp_sc, hmoeb_log,
      hmuI_V_sc, hmuI_Vp_sc, h2_10_pl, hM_log_nn, hM_pl_nn, hC_exc_nn, hscp_nn]
  · -- Clause 2: Upper branch `Y < p ≤ X^{1/2 - η}` (`D_{f_R}(p) = -X / p + O_{A, η}(X / (p (log X)^A))`)
    rintro ⟨hYp_gt, hp_hi⟩
    have hp_pow : (p : ℝ) ≤ (X : ℝ) ^ (1 / 2 - η₁) :=
      hp_hi.trans (Real.rpow_le_rpow_of_exponent_le h1X (by linarith))
    have hUp : U < p := lt_of_le_of_lt hU_le_Y hYp_gt
    obtain ⟨hYp_Xp, hpX, hcore_diff⟩ := prime_fiber_common_factorization
      h9 hl hη₁0 hη₁_q hη₀ hU_le_Y hV_le_Y hYr_le hδ0 hZ1 hZX hZ_lo hreta4 hsh_marg hhi_marg
      ρ hρ_bd hp hpndvdX hUp hp_pow
    obtain ⟨_, hM_X4, hRM_X4, _, hrem_sc, hlog_sc, hpl_sc⟩ := herr_scale hp_pow
    have hYp_div0 : Y / p = 0 := Nat.div_eq_of_lt hYp_gt
    have hVp_div0 : V / p = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt hV_le_Y hYp_gt)
    have hYp_eq1 : Y_p = 1 := by dsimp [Y_p]; rw [hYp_div0]; rfl
    have hT_lt_p : T < p := by
      have hTY : T ≤ Y := by
        have hTr : (T : ℝ) ≤ (Y : ℝ) :=
          (Nat.floor_le (by positivity)).trans
            ((Real.rpow_le_rpow_of_exponent_le h1X (by dsimp [η_R]; linarith)).trans hYlo)
        exact_mod_cast hTr
      exact lt_of_le_of_lt hTY hYp_gt
    have hρ'1 : ρ' 1 = 1 := fiberRho_one_of_gt hρ1 hp hT_lt_p
    have hlow0 : ∀ m' : ℕ, WeightedPan.low m' 0 = 0 := fun m' => by unfold WeightedPan.low; simp
    have hmuI0 : ∀ m' : ℕ, muTypeI U 0 m' = 0 := by
      intro m'; unfold muTypeI; rw [mul_zero]
      have h0 : ∀ d ∈ m'.divisors.filter (fun d => d ≤ 0), gammaUV U 0 d = 0 := by
        intro d hd; exfalso
        exact (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne' (Nat.eq_zero_of_le_zero (mem_filter.mp hd).2)
      rw [sum_eq_zero h0, neg_zero]
    let S_dom := (Ioc Y_p X_p).filter (fun m' => Nat.Coprime m' M)
    change |primeFiberCorr X T U V Y ρ p -
      ∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' *
          (-(WeightedPan.low m' Y - WeightedPan.low m' (Y / p) +
              Real.log (p : ℝ) * ∑ d₁ ∈ Icc 1 (Y / p), if d₁ ∣ m' then (moebius d₁ : ℝ) else 0) +
            (muTypeI U V m' - muTypeI U (V / p) m') * (Real.log (p : ℝ) + Real.log (m' : ℝ)))| ≤ _ at hcore_diff
    simp only [hYp_div0, hVp_div0, hlow0, hmuI0, Icc_eq_empty (by decide : ¬ 1 ≤ 0),
      sum_empty, mul_zero, sub_zero, add_zero] at hcore_diff
    have hlow_Y := sieved_low_coprime_approx hl hM1 hT1 hZ1 hTTZ_X hYX hYTZ1 hYp_Xp
      ρ' hρ'_sf hρ'_bd hε_log_nn hε_pl_nn
      (by
        have hY_rt : root X η_inv ≤ (Y : ℝ) :=
          hYTZ_root.trans (by exact_mod_cast Nat.div_le_self Y _)
        simpa only [ε_log, show (A + 30) + 2 = A + 32 by ring] using
          hlog_X M Y hM1 hM_X4 hY_rt hYX)
      (fun R hR u hu => by
        obtain ⟨hR2, hR_hi⟩ := mem_Icc.mp hR
        have hYR_root : root X η_inv ≤ (u : ℝ) :=
          hYTZ_root.trans (by exact_mod_cast (Nat.div_le_div_left hR_hi (by omega)).trans (mem_Icc.mp hu).1)
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) u (Nat.mul_pos (by omega) hM1) (hRM_X4 R (mem_Icc.mpr ⟨by omega, hR_hi⟩))
            hYR_root ((mem_Icc.mp hu).2.trans hYX))
    rw [hρ'1, one_pow, one_mul] at hlow_Y
    have hmuI_V := sieved_muTypeI_coprime_bound hl hM1 hT1 hZ1 hTTZ_X hUX hVX hYX hUV_Y
      hp.one_le hpX hYp1 hYp_Xp hXp_X ρ' hρ'_sf hρ'_bd hε_pl_nn
      (Or.inl fun R hR R₂ hR₂ => by
        obtain ⟨hR1, hR_hi⟩ := mem_Icc.mp hR
        have hR₂_le : R₂ ≤ T * T * Z₀ := (Nat.le_of_dvd hR1 (Nat.mem_divisors.mp hR₂).1).trans hR_hi
        have hu_root : root X η_inv ≤ ((V / R₂ : ℕ) : ℝ) :=
          hVTZ_root.trans (by exact_mod_cast Nat.div_le_div_left hR₂_le (Nat.pos_of_mem_divisors hR₂))
        simpa only [ε_pl, show (A + 30) + 3 = A + 33 by ring] using
          hpl_X (R * M) (V / R₂) (Nat.mul_pos hR1 hM1) (hRM_X4 R hR) hu_root
            ((Nat.div_le_self V R₂).trans hVX))
    have hdisc : |(X : ℝ) / (p : ℝ) - ((X_p - Y_p : ℕ) : ℝ)| ≤ 6 * (scale X A / (p : ℝ)) := by
      have hd_le3 : |(X : ℝ) / (p : ℝ) - ((X_p - Y_p : ℕ) : ℝ)| ≤ 3 := by
        rw [hYp_eq1]
        have hXp1 : 1 ≤ X_p := hYp_eq1 ▸ hYp_Xp
        rw [Nat.cast_sub hXp1, Nat.cast_one]
        have hd := Nat.div_add_mod (X - 1) p
        have hm := Nat.mod_lt (X - 1) hp.pos
        have hc1 : (p : ℝ) * (X_p : ℝ) ≤ (X : ℝ) - 1 := by
          have : p * ((X - 1) / p) ≤ X - 1 := Nat.mul_div_le (X - 1) p
          have hx_sub : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
            rw [Nat.cast_sub hx1, Nat.cast_one]
          rw [← hx_sub]; exact_mod_cast this
        have hc2 : (X : ℝ) - 1 ≤ (p : ℝ) * (X_p : ℝ) + (p : ℝ) := by
          have : X - 1 ≤ p * ((X - 1) / p) + p := by omega
          have hx_sub : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
            rw [Nat.cast_sub hx1, Nat.cast_one]
          rw [← hx_sub]; exact_mod_cast this
        have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
        rw [abs_le]
        constructor
        · rw [le_sub_iff_add_le, le_div_iff₀ hp_pos]; nlinarith only [hc1, hc2, hp1r, hp_pos]
        · rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; nlinarith only [hc1, hc2, hp1r, hp_pos]
      have h1_le_2sc : (1 : ℝ) ≤ 2 * (scale X A / (p : ℝ)) := by
        unfold scale
        rw [show 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A / (p : ℝ)) =
            2 * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (p : ℝ)) by ring,
          one_le_div (mul_pos (Real.rpow_pos_of_pos hlog_pos A) hp_pos)]
        calc (Real.log (X : ℝ)) ^ A * (p : ℝ)
            ≤ (root X (1 / 2) / 2) * (X : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul h12_marg
                (hp_pow.trans (Real.rpow_le_rpow_of_exponent_le h1X (by linarith)))
                hp_pos.le (by unfold root; positivity)
          _ ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) := by
              unfold root
              exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) one_le_two) (by positivity)
          _ = (X : ℝ) := by rw [← Real.rpow_add hXp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
          _ ≤ 2 * (X : ℝ) := by linarith
      linarith only [hd_le3, h1_le_2sc, hscp_nn]
    have hL11_22 : (Real.log (X : ℝ)) ^ 11 ≤ (Real.log (X : ℝ)) ^ 22 := pow_le_pow_right₀ hl (by decide)
    have hL5_7 : (Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 7 := pow_le_pow_right₀ hl (by decide)
    have hpl11_sc : ((X_p - Y_p : ℕ) : ℝ) * ε_pl * (Real.log (X : ℝ)) ^ 11 ≤ M_pl * (scale X A / (p : ℝ)) :=
      (mul_le_mul_of_nonneg_left hL11_22 (by positivity)).trans hpl_sc
    have hrem5_Y : ((T * T * Z₀ * Y : ℕ) : ℝ) * ((exceptional M).card : ℝ) * (Real.log (X : ℝ)) ^ 5 ≤
        (C_exc + 1) * (scale X A / (p : ℝ)) :=
      (mul_le_mul_of_nonneg_left hL5_7 (by positivity)).trans hrem_sc
    have hlow_Y_sc : |(∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * WeightedPan.low m' Y) -
        ((X_p - Y_p : ℕ) : ℝ)| ≤
        (4 * M_log + 12 * (2 : ℝ) ^ 10 * M_pl + 64 * (C_exc + 1)) * (scale X A / (p : ℝ)) :=
      hlow_Y.trans (by linarith only [hlog_sc, hpl11_sc, hrem5_Y])
    have hmuI_V_sc : |∑ m' ∈ S_dom,
        (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
          boundedSqPresieve T ρ' m' * muTypeI U V m' *
            (Real.log (p : ℝ) + Real.log (m' : ℝ))| ≤
        (24 * (2 : ℝ) ^ 20 * M_pl + 768 * (C_exc + 1)) * (scale X A / (p : ℝ)) :=
      hmuI_V.trans (by linarith only [hpl_sc, hrem_sc])
    have hup_split :
        (∑ m' ∈ S_dom,
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' *
            (-WeightedPan.low m' Y +
              muTypeI U V m' * (Real.log (p : ℝ) + Real.log (m' : ℝ)))) =
        -(∑ m' ∈ S_dom,
            (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
              boundedSqPresieve T ρ' m' * WeightedPan.low m' Y) +
        (∑ m' ∈ S_dom,
          (∑ a₀ ∈ Icc 1 Z₀, if a₀ ^ 2 ∣ m' then (moebius a₀ : ℝ) else 0) *
            boundedSqPresieve T ρ' m' * muTypeI U V m' *
              (Real.log (p : ℝ) + Real.log (m' : ℝ))) := by
      rw [← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun m' _ => by ring
    have h2_10_20 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 20 := by norm_num
    have h2_10_pl : (2 : ℝ) ^ 10 * (M_pl * (scale X A / (p : ℝ))) ≤
        (2 : ℝ) ^ 20 * (M_pl * (scale X A / (p : ℝ))) :=
      mul_le_mul_of_nonneg_right h2_10_20 (mul_nonneg hM_pl hscp_nn)
    have hM_log_nn : 0 ≤ M_log * (scale X A / (p : ℝ)) := mul_nonneg hM_log hscp_nn
    have hM_pl_nn : 0 ≤ M_pl * (scale X A / (p : ℝ)) := mul_nonneg hM_pl hscp_nn
    have hC_exc_nn : 0 ≤ (C_exc + 1) * (scale X A / (p : ℝ)) :=
      mul_nonneg (by linarith only [hC_exc]) hscp_nn
    rw [hup_split] at hcore_diff
    rw [abs_le] at hcore_diff hlow_Y_sc hmuI_V_sc hdisc ⊢
    dsimp [K_fib]
    constructor <;> linarith only [hcore_diff, hlow_Y_sc, hmuI_V_sc, hdisc,
      h2_10_pl, hM_log_nn, hM_pl_nn, hC_exc_nn, hscp_nn]

end

#print axioms prefixSum_coprime_approx_fullProgErr
#print axioms tau_pow_fullProgErr_cauchy
#print axioms high_sqfactor_corr_tail
#print axioms copLatticeCount_approx
#print axioms abel_direct_log_Ioc
#print axioms abel_reflected_log_Ioc
#print axioms invCop_low_r1
#print axioms invCop_low_gt1_annihilation
#print axioms invCop_gammaUV_bound
#print axioms per_modulus_composite_K_UVY_bound
#print axioms aggregate_sieved_K_UVY_progressions
#print axioms bilateral_typeI_premise_unconditional
#print axioms theorem14v_bilateral_typeII_RX_unconditional
#print axioms bilateral_left_peel_premise_unconditional
#print axioms theorem14vii_bilateral_pure_composite_RX_unconditional
#print axioms prime_fiber_divisibility_jump_unconditional
end GoldbachZfcReduction.Paper7BilateralUnconditional
