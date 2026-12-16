import Paper7LevelOne
import PsiFromMobius
import ConductorTail

/- Unconditional odd-conductor Siegel-Walfisz and even-target coprime
   Bombieri-Vinogradov (`Paper7Ordinary.Progressions`) in ZFC.
   Every primitive quadratic character of odd modulus has squarefree modulus
   by nilpotent binomial expansion `(1 + d*c)^p = 1` in `ZMod r`. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.OddProgressions
noncomputable section
open Finset Filter DirichletCharacter BVCharacter BVConductor BVSmall
open ConductorBias ConductorTail UniformTransfer SquareScales
open TwistDecay SiegelEnd Paper7Ordinary ProgressionBridge
open scoped Classical

theorem nilpotent_one_add_pow {R : Type*} [CommRing R] {y : R} (hy : y ^ 2 = 0) (m : ℕ) :
    (1 + y) ^ m = 1 + (m : R) * y := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    calc (1 + (k : R) * y) * (1 + y)
        = 1 + ((k : R) + 1) * y + (k : R) * y ^ 2 := by ring
      _ = 1 + ((k : R) + 1) * y := by rw [hy, mul_zero, add_zero]

theorem odd_unit_of_pow_and_sq_one {α : Type*} [CommMonoid α] {z : α} {p : ℕ}
    (hp : _root_.Odd p) (hzp : z ^ p = 1) (hz2 : z ^ 2 = 1) : z = 1 := by
  obtain ⟨k, rfl⟩ := hp
  calc z = 1 ^ k * z := by simp
    _ = (z ^ 2) ^ k * z := by rw [hz2]
    _ = z ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ]
    _ = 1 := hzp

theorem odd_of_dvd_odd {a b : ℕ} (hab : a ∣ b) (hb : _root_.Odd b) : _root_.Odd a := by
  by_contra ha
  have h2a : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ha)
  have h2b : 2 ∣ b := dvd_trans h2a hab
  obtain ⟨k, hk⟩ := hb
  obtain ⟨m, hm⟩ := h2b
  omega

theorem odd_of_coprime_even {d X : ℕ} (hc : Nat.Coprime d X) (he : Even X) : _root_.Odd d := by
  by_contra hd
  have h2d : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hd)
  have h2X : 2 ∣ X := even_iff_two_dvd.mp he
  have h2g : 2 ∣ Nat.gcd d X := Nat.dvd_gcd h2d h2X
  rw [hc.gcd_eq_one] at h2g
  norm_num at h2g

theorem odd_primitive_quadratic_squarefree {r : ℕ} (hr : 2 ≤ r) (ho : _root_.Odd r)
    (χ : DirichletCharacter ℂ r) (hχ : IsPrimitive χ) (hsq : χ ^ 2 = 1) :
    Squarefree r := by
  letI : NeZero r := ⟨by omega⟩
  letI : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_dvd : p ∣ r := dvd_trans (dvd_mul_left p p) hpp
  have hp_odd : _root_.Odd p := odd_of_dvd_odd hp_dvd ho
  let d := r / p
  have hpd : p * d = r := Nat.mul_div_cancel' hp_dvd
  have hd : d ∣ r := ⟨p, by rw [mul_comm, hpd]⟩
  have hd_lt : d < r := Nat.div_lt_self (by omega) hp.one_lt
  have hp_dvd_d : p ∣ d := by
    have hmul : p * p ∣ p * d := by rwa [hpd]
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
  have hr_d2 : r ∣ d ^ 2 := by
    rw [sq, ← hpd]
    exact Nat.mul_dvd_mul_right hp_dvd_d d
  have hf : FactorsThrough χ d := by
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    let a := (x : ZMod r).val
    have ha : (x : ZMod r) = (a : ZMod r) := (ZMod.natCast_zmod_val _).symm
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have h0 : a = 0 := by omega
      rw [h0, Nat.cast_zero] at ha
      exact not_isUnit_zero (ha ▸ x.isUnit)
    have hmod_z : (a : ZMod d) = ((1 : ℕ) : ZMod d) := by
      rw [← ConductorExact.unit_cast hd x a ha, hx, Units.val_one, Nat.cast_one]
    have hmod : a ≡ 1 [MOD d] := (ZMod.natCast_eq_natCast_iff a 1 d).mp hmod_z
    have hd_sub : d ∣ a - 1 := (Nat.modEq_iff_dvd' ha_pos).mp hmod.symm
    obtain ⟨c, hc⟩ := hd_sub
    have ha_eq : a = 1 + d * c := by omega
    let y : ZMod r := (d : ZMod r) * (c : ZMod r)
    have hx_eq : (x : ZMod r) = 1 + y := by
      rw [ha, ha_eq]
      push_cast
      rfl
    have hy2 : y ^ 2 = 0 := by
      have hd2_zero : ((d ^ 2 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd (d ^ 2) r).mpr hr_d2
      calc y ^ 2 = ((d : ZMod r) ^ 2) * (c : ZMod r) ^ 2 := by dsimp [y]; ring
        _ = ((d ^ 2 : ℕ) : ZMod r) * (c : ZMod r) ^ 2 := by push_cast; rfl
        _ = 0 := by rw [hd2_zero, zero_mul]
    have hxp_val : ((x ^ p : (ZMod r)ˣ) : ZMod r) = 1 := by
      rw [Units.val_pow_eq_pow_val, hx_eq, nilpotent_one_add_pow hy2 p]
      have hpy : (p : ZMod r) * y = 0 := by
        dsimp [y]
        calc (p : ZMod r) * ((d : ZMod r) * (c : ZMod r))
            = ((p * d : ℕ) : ZMod r) * (c : ZMod r) := by push_cast; ring
          _ = ((r : ℕ) : ZMod r) * (c : ZMod r) := by rw [hpd]
          _ = 0 := by rw [ZMod.natCast_self r, zero_mul]
      rw [hpy, add_zero]
    have hxp : x ^ p = 1 := Units.ext hxp_val
    have hzp : (χ.toUnitHom x) ^ p = 1 := by rw [← map_pow, hxp, map_one]
    have hz2 : (χ.toUnitHom x) ^ 2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom]
      have h1 : (χ (x : ZMod r)) ^ 2 = (χ ^ 2) (x : ZMod r) := by simp [sq]
      rw [h1, hsq, MulChar.one_apply x.isUnit]
    exact odd_unit_of_pow_and_sq_one hp_odd hzp hz2
  have hh : χ.conductor ≤ d := Nat.sInf_le (s := χ.conductorSet) hf
  rw [(isPrimitive_def χ).mp hχ] at hh
  omega

theorem char_mod_one_eq_one (χ : DirichletCharacter ℂ 1) : χ = 1 := by
  ext x
  have hx1 : x = 1 := Subsingleton.elim x 1
  simp [hx1]

theorem err_mod_one_norm (χ : DirichletCharacter ℂ 1) (t : ℕ) :
    ‖err χ t‖ = |ModThree.err t| := by
  have hχ : χ = 1 := char_mod_one_eq_one χ
  subst hχ
  have htw : twist (1 : DirichletCharacter ℂ 1) t = (ModThree.psi t : ℂ) := by
    unfold twist ModThree.psi
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    have hu : IsUnit (n : ZMod 1) := Subsingleton.elim (n : ZMod 1) 1 ▸ isUnit_one
    rw [MulChar.one_apply hu, one_mul]
  unfold err ModThree.err
  rw [if_pos rfl, htw]
  norm_cast

theorem odd_siegel_walfisz {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 0 < r → _root_.Odd r →
      (r : ℝ) ≤ (Real.log t) ^ c →
      ∀ χ : DirichletCharacter ℂ r, IsPrimitive χ → ‖err χ t‖ ≤ H * scale t b := by
  obtain ⟨C₁, hC₁, h₁⟩ := PsiFromMobius.quantitative b hb
  obtain ⟨C₂, hC₂, h₂⟩ := SiegelEnd.control hb hc
  let H := max C₁ (max C₂ 2988)
  have hH : 0 ≤ H := le_trans hC₁ (le_max_left _ _)
  refine ⟨H, hH, ?_⟩
  filter_upwards [h₁, h₂, TwistDecay.nonreal hb hc, absorb b] with t ht₁ ht₂ hnr h0
  have hs_nn : 0 ≤ scale t b := by
    have : 0 < Real.log t := by linarith [h0.2.1]
    unfold scale; positivity
  intro r hr ho hrc χ hχ
  rcases eq_or_lt_of_le (show 1 ≤ r from hr) with rfl | hr2
  · rw [err_mod_one_norm]
    exact ht₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn)
  · have hne : χ ≠ 1 := by
      rintro rfl
      have hcond := (isPrimitive_def (1 : DirichletCharacter ℂ r)).mp hχ
      rw [conductor_one (by omega : r ≠ 0)] at hcond
      omega
    have herr : err χ t = twist χ t := by rw [err, if_neg hne, sub_zero]
    rw [herr]
    by_cases hsq : χ ^ 2 = 1
    · have hsf : Squarefree r := odd_primitive_quadratic_squarefree hr2 ho χ hχ hsq
      exact (ht₂ r hr2 ho hsf hrc χ hχ).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs_nn)
    · exact (hnr r hr hrc χ hsq).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs_nn)

theorem odd_maximal {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, 0 < r → _root_.Odd r →
      (r : ℝ) ≤ (Real.log X) ^ c → BVConductor.weight X r ≤ H * scale X b := by
  obtain ⟨H, hH, h⟩ := odd_siegel_walfisz (b := b) (c := 2 * c) hb (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let C := 1 + H * (2 : ℝ) ^ b
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [absorb b, eventually_ge_atTop (N * N),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ))] with X hx hnx hl
  change 4 ≤ Real.log X at hl
  intro r hr ho hr'
  have hp : 0 ≤ scale X b := by
    have : 0 < Real.log X := by linarith
    unfold scale; positivity
  have ha : ∀ χ ∈ primitive r, peak X χ ≤ C * scale X b := by
    intro χ hχ
    apply sup'_le
    intro t ht
    have hu := Nat.le_of_lt_succ (mem_range.mp ht)
    by_cases hs : t ≤ Nat.sqrt X
    · apply ((BVSmall.early χ hx.2.1 hs).trans hx.2.2).trans
      exact le_mul_of_one_le_left hp (by unfold C; exact le_add_of_nonneg_right (by positivity))
    have htx := lt_of_not_ge hs
    have hn : N ≤ t := by
      by_contra h_not
      have he := lt_of_not_ge h_not
      exact not_le_of_gt (Nat.sqrt_lt.mp htx) ((Nat.mul_le_mul he.le he.le).trans hnx)
    obtain ⟨h1, h2⟩ := BVSmall.late hl (by have := hx.1; omega) htx hu hb hc
    apply (hN t hn r hr ho (hr'.trans h1) χ (mem_filter.mp hχ).2).trans
    refine (mul_le_mul_of_nonneg_left h2 hH).trans ?_
    unfold C; linarith
  rw [BVConductor.weight, div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hr)]
  apply (sum_le_card_nsmul _ _ _ ha).trans
  rw [nsmul_eq_mul, mul_comm (C * scale X b)]
  have hn : (primitive r).card ≤ r.totient := by
    rw [← size hr, ← card_univ]
    exact card_le_card (subset_univ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by unfold C; positivity)

def oddFamily (X q : ℕ) : ℝ := if _root_.Odd q then family X q else 0

theorem oddFamily_nonneg (X q : ℕ) : 0 ≤ oddFamily X q := by
  unfold oddFamily
  split_ifs
  · exact family_nonneg X q
  · exact le_rfl

theorem oddFamily_envelope {X : ℕ} (he : Even X) (Q : ℕ) :
    ProgressionBridge.Envelope X Q (oddFamily X) := by
  refine ⟨fun q _ => oddFamily_nonneg X q, ?_⟩
  intro q hq hc t ht
  have ho : _root_.Odd q := odd_of_coprime_even hc he
  rw [oddFamily, if_pos ho]
  exact BVCharacter.estimate (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hq).1) hc ht

theorem oddFamily_pointwise {X R q : ℕ} (hl : 1 ≤ Real.log X) (hq : q ∈ Icc 1 X) :
    oddFamily X q ≤ excess X R q +
      (∑ r ∈ (Icc 1 R).filter (fun r => _root_.Odd r ∧ r ∣ q), mass X r) / q.totient := by
  have hdiv_pos : 0 ≤ (∑ r ∈ (Icc 1 R).filter (fun r => _root_.Odd r ∧ r ∣ q), mass X r) / q.totient :=
    div_nonneg (sum_nonneg fun _ _ => BVConductor.positive X _) (Nat.cast_nonneg _)
  unfold oddFamily
  split_ifs with ho
  · obtain ⟨hq1, hqX⟩ := mem_Icc.mp hq
    apply (BVConductor.conductor_bound hl hq1 hqX).trans
    unfold excess
    have hsplit : (∑ r ∈ q.divisors, mass X r) ≤
        (∑ r ∈ q.divisors, ConductorBias.high X R r) +
        (∑ r ∈ (Icc 1 R).filter (fun r => _root_.Odd r ∧ r ∣ q), mass X r) := by
      have hlow_eq : q.divisors.filter (fun r => r ≤ R) =
          (Icc 1 R).filter (fun r => _root_.Odd r ∧ r ∣ q) := by
        ext r
        simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨⟨hrq, _⟩, hrR⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hrq hq1, hrR⟩, odd_of_dvd_odd hrq ho, hrq⟩
        · rintro ⟨⟨_, hrR⟩, _, hrq⟩
          exact ⟨⟨hrq, by omega⟩, hrR⟩
      rw [← hlow_eq]
      apply le_of_eq
      calc (∑ r ∈ q.divisors, mass X r)
          = ∑ r ∈ q.divisors, (ConductorBias.high X R r + if r ≤ R then mass X r else 0) := by
            refine sum_congr rfl fun r _ => ?_
            unfold ConductorBias.high
            by_cases hrR : r ≤ R
            · simp [hrR, not_lt_of_ge hrR]
            · simp [hrR, lt_of_not_ge hrR]
        _ = (∑ r ∈ q.divisors, ConductorBias.high X R r) +
              (∑ r ∈ q.divisors.filter (fun r => r ≤ R), mass X r) := by
            rw [sum_add_distrib, sum_filter]
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hdiv_le := div_le_div_of_nonneg_right hsplit htot_pos.le
    rw [add_div] at hdiv_le
    linarith
  · exact add_nonneg (excess_pos X R q) hdiv_pos

theorem odd_family_bv {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (b + 8) →
      (∑ q ∈ Icc 1 Q, oddFamily X q) ≤ B * scale X b := by
  obtain ⟨H, hH, hmax⟩ := odd_maximal (b := 2 * b + 10) (c := b + 8) (by linarith) (by linarith)
  refine ⟨(18 * VaughanMoment.C + 1) + 6 * H, by have := VaughanMoment.positive; positivity, ?_⟩
  filter_upwards [hmax, ConductorTail.uniform hb, absorb b] with X hm htail hx Q hQ
  obtain ⟨h9, hl, _⟩ := hx
  have hp : 0 < Real.log X := by linarith
  have hQX : Q ≤ X := by
    have h1 : (Q : ℝ) ≤ Real.sqrt X :=
      hQ.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    have h2 : Q ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      have hsq := mul_le_mul h1 h1 (by positivity) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hsq
      exact_mod_cast hsq
    exact h2.trans (Nat.sqrt_le_self X)
  let R := ConductorTail.cutoff X b
  have hR_le : (R : ℝ) ≤ (Real.log X) ^ (b + 8) := Nat.floor_le (by positivity)
  have hpt : (∑ q ∈ Icc 1 Q, oddFamily X q) ≤
      (∑ q ∈ Icc 1 Q, excess X R q) +
      (∑ q ∈ Icc 1 Q, (∑ r ∈ (Icc 1 R).filter (fun r => _root_.Odd r ∧ r ∣ q), mass X r) / q.totient) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun q hq =>
      oddFamily_pointwise hl (Icc_subset_Icc_right hQX hq)
  have hexch : (∑ q ∈ Icc 1 Q,
      (∑ r ∈ (Icc 1 R).filter (fun r => _root_.Odd r ∧ r ∣ q), mass X r) / q.totient) =
      ∑ r ∈ (Icc 1 R).filter _root_.Odd,
        mass X r * ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient : ℝ)⁻¹ := by
    calc (∑ q ∈ Icc 1 Q,
            (∑ r ∈ (Icc 1 R).filter (fun r => _root_.Odd r ∧ r ∣ q), mass X r) / q.totient)
        = ∑ q ∈ Icc 1 Q, ∑ r ∈ (Icc 1 R).filter _root_.Odd,
            if r ∣ q then mass X r * (q.totient : ℝ)⁻¹ else 0 := by
          refine sum_congr rfl fun q _ => ?_
          rw [sum_div, ← sum_filter, filter_filter]
          refine sum_congr rfl fun r _ => by ring
      _ = ∑ r ∈ (Icc 1 R).filter _root_.Odd,
            ∑ q ∈ Icc 1 Q, if r ∣ q then mass X r * (q.totient : ℝ)⁻¹ else 0 := sum_comm
      _ = ∑ r ∈ (Icc 1 R).filter _root_.Odd,
            mass X r * ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient : ℝ)⁻¹ := by
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum, sum_filter]
  have hlow_bound : (∑ r ∈ (Icc 1 R).filter _root_.Odd,
      mass X r * ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient : ℝ)⁻¹) ≤
      6 * H * scale X b := by
    calc (∑ r ∈ (Icc 1 R).filter _root_.Odd,
            mass X r * ∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient : ℝ)⁻¹)
        ≤ ∑ r ∈ (Icc 1 R).filter _root_.Odd,
            mass X r * (6 * (Real.log X) ^ 2 * (r.totient : ℝ)⁻¹) := by
          refine sum_le_sum fun r hr => ?_
          have hr1 : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
          exact mul_le_mul_of_nonneg_left (BVConductor.multiples hl hQX hr1)
            (BVConductor.positive X r)
      _ = 6 * (Real.log X) ^ 2 * ∑ r ∈ (Icc 1 R).filter _root_.Odd, BVConductor.weight X r := by
          rw [mul_sum]
          refine sum_congr rfl fun r _ => ?_
          unfold BVConductor.weight
          ring
      _ ≤ 6 * (Real.log X) ^ 2 *
            (((Icc 1 R).filter _root_.Odd).card • (H * scale X (2 * b + 10))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun r hr => ?_) (by positivity)
          obtain ⟨hrI, hro⟩ := mem_filter.mp hr
          obtain ⟨hr1, hrR⟩ := mem_Icc.mp hrI
          exact hm r hr1 hro ((show (r : ℝ) ≤ R by exact_mod_cast hrR).trans hR_le)
      _ ≤ 6 * (Real.log X) ^ 2 * ((Real.log X) ^ (b + 8) * (H * scale X (2 * b + 10))) := by
          rw [nsmul_eq_mul]
          have hcard : (((Icc 1 R).filter _root_.Odd).card : ℝ) ≤ (Real.log X) ^ (b + 8) := by
            have hc1 : ((Icc 1 R).filter _root_.Odd).card ≤ R :=
              (card_le_card (filter_subset _ _)).trans (by simp)
            exact (show (((Icc 1 R).filter _root_.Odd).card : ℝ) ≤ R by exact_mod_cast hc1).trans hR_le
          have hnn : 0 ≤ H * scale X (2 * b + 10) := by unfold scale; positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hnn) (by positivity)
      _ = 6 * H * scale X b := by
          unfold scale
          rw [show 2 * b + 10 = b + (b + 8) + 2 by ring,
            Real.rpow_add hp (b + (b + 8)) 2, Real.rpow_two,
            Real.rpow_add hp b (b + 8)]
          have h1 := Real.rpow_pos_of_pos hp b
          have h2 := Real.rpow_pos_of_pos hp (b + 8)
          field_simp
          ring
  rw [hexch] at hpt
  calc (∑ q ∈ Icc 1 Q, oddFamily X q)
      ≤ (18 * VaughanMoment.C + 1) * scale X b + 6 * H * scale X b :=
        hpt.trans (add_le_add (htail Q hQ) hlow_bound)
    _ = ((18 * VaughanMoment.C + 1) + 6 * H) * scale X b := by ring

/-- Full unconditional Bombieri-Vinogradov prefix envelope for all even targets `X`
    (`Paper7Ordinary.Progressions`) in ZFC. -/
theorem unconditional_progressions : Paper7Ordinary.Progressions := by
  intro A ha
  obtain ⟨B, hb, h⟩ := odd_family_bv (b := 2 * A + 6) (by linarith)
  refine ⟨B, hb, ?_⟩
  filter_upwards [h, absorb A] with X ht hx he
  refine ⟨oddFamily X, oddFamily_envelope he (level X A), ?_⟩
  rw [show 2 * A + 5 + 1 = 2 * A + 6 by ring]
  have hl : 1 ≤ Real.log X := hx.2.1
  have hp : 0 < Real.log X := by linarith
  have hlev : (level X A : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (2 * A + 6 + 8) := by
    apply (Nat.floor_le (by positivity)).trans
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (Real.rpow_pos_of_pos hp _)
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    fun q _ _ => oddFamily_nonneg X q).trans (ht (level X A) hlev)

end

#print axioms nilpotent_one_add_pow
#print axioms odd_unit_of_pow_and_sq_one
#print axioms odd_of_dvd_odd
#print axioms odd_of_coprime_even
#print axioms odd_primitive_quadratic_squarefree
#print axioms char_mod_one_eq_one
#print axioms err_mod_one_norm
#print axioms odd_siegel_walfisz
#print axioms odd_maximal
#print axioms oddFamily_nonneg
#print axioms oddFamily_envelope
#print axioms oddFamily_pointwise
#print axioms odd_family_bv
#print axioms unconditional_progressions
end GoldbachZfcReduction.OddProgressions
