import PresieveSupport
import Mathlib.NumberTheory.Bertrand

/- Strengthen the obstruction to squarefree m in the middle third of [1,X].
   Both p and q exceed 15 and both are coprime to X. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.InteriorCounterexample
noncomputable section
open Finset PresieveSupport

theorem adjoin {T q m : ℕ} (hq : q.Prime) (ht : T < q) (hm : 0 < m)
    (f : ℕ → ℝ) : boundedSqPresieve T f (m*q) = boundedSqPresieve T f m := by
  have hz := Nat.mul_pos hm hq.pos
  have hs : (m*q).divisors.filter (fun d => d ≤ T) =
      m.divisors.filter (fun d => d ≤ T) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hu⟩
      have hp := Nat.pos_of_dvd_of_pos hd hz
      have hc := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp (hu.trans_lt ht))).symm
      exact ⟨⟨hc.dvd_of_dvd_mul_right hd,hm.ne'⟩,hu⟩
    · exact fun h => ⟨⟨dvd_mul_of_dvd_left h.1.1 q,hz.ne'⟩,h.2⟩
  simp only [boundedSqPresieve,hs]

/-- An unbounded family satisfying the scale, coprimality and squarefreeness
    requirements. q1=3, q2=5, m''=p*q. -/
theorem interior (M : ℕ) :
    ∃ X T p q : ℕ, M ≤ X ∧ Even X ∧ X = T^12 ∧ (X:ℝ)^(((1:ℝ)/6)/2) = T ∧
    p.Prime ∧ q.Prime ∧ 15 < p ∧ p < T ∧ T < q ∧
    X < 3*(15*p*q) ∧ 3*(15*p*q) ≤ 2*X ∧ Squarefree (15*p*q) ∧
    Nat.Coprime (15*p*q) X ∧
    0 < (∑ u ∈ (15*p*q).divisors.filter
      (fun u => u ≤ T ∧ Nat.Coprime u X), rho T u)^2 := by
  obtain ⟨X,T,p,hM,he,hX,hscale,hp,h15,hpT,_,hc,hpos⟩ := unbounded M
  have hT : 16 < T := by omega
  have hl : 45*p*T ≤ X := by
    calc
      _ ≤ 45*T*T := by gcongr
      _ ≤ T^4 := by
        have h : 45 ≤ T^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_right (T^2) h]
      _ ≤ _ := hX.symm ▸ Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 4 ≤ 12)
  have hden : 0 < 45*p := by omega
  have hB : T ≤ X/(45*p) := (Nat.le_div_iff_mul_le hden).mpr
    (by rw [Nat.mul_comm]; exact hl)
  obtain ⟨q,hq,hq1,hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (X/(45*p)) (by omega)
  have htq := hB.trans_lt hq1
  have hu : X < 3*(15*p*q) := by
    have h := (lt_of_not_ge (mt (Nat.le_div_iff_mul_le hden).mpr
      (not_le.mpr hq1)) : X < q*(45*p))
    nlinarith
  have hv : 3*(15*p*q) ≤ 2*X := by
    have hm := Nat.mul_le_mul_right (45*p) hq2
    nlinarith [Nat.div_mul_le_self X (45*p)]
  have hqt := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0 < T) htq)
  have hcq : Nat.Coprime q X := by rw [hX]; exact hqt.pow_right 12
  have hcm := Nat.coprime_mul_iff_left.mpr (show Nat.Coprime (15*p) X ∧ Nat.Coprime q X from ⟨hc,hcq⟩)
  have hpc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 15) h15)).symm
  have hqc : Nat.Coprime (15*p) q := by
    apply Nat.coprime_mul_iff_left.mpr
    exact ⟨(hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos (by omega))).symm⟩
  have hs15 : Squarefree (15:ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree⟩
  have hsf := (Nat.squarefree_mul hpc).mpr ⟨hs15,hp.squarefree⟩
  refine ⟨X,T,p,q,hM,he,hX,hscale,hp,hq,h15,hpT,htq,hu,hv,
    (Nat.squarefree_mul hqc).mpr ⟨hsf,hq.squarefree⟩,hcm,?_⟩
  rw [remove_coprime hcm,adjoin hq htq (by omega)]
  rw [remove_coprime hc] at hpos
  exact hpos

/-- Restore the hypothesis used in the proof of (vii), in the weaker
    form gcd(k, T!)=1. The remaining factor k can be composite. -/
theorem rough_remainder {T a b k X : ℕ} (U : ℝ) (ha : a.Prime) (hb : b.Prime)
    (hab : a < b) (hle : a*b ≤ T) (hk : 0 < k) (hr : Nat.Coprime k T.factorial)
    (hx : Nat.Coprime (a*b*k) X) :
    (∑ u ∈ (a*b*k).divisors.filter (fun d => d ≤ T ∧ Nat.Coprime d X),
      (ArithmeticFunction.moebius u : ℝ) * (1 - Real.log u / Real.log U))^2 = 0 := by
  have hf : (a*b*k).divisors.filter (fun d => d ≤ T ∧ Nat.Coprime d X) =
      (a*b*k).divisors.filter (fun d => d ≤ T) := by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hx.of_dvd_left (Nat.mem_divisors.mp h.1).1⟩⟩
  have hpos := Nat.mul_pos ha.pos hb.pos
  have hs : (a*b*k).divisors.filter (fun d => d ≤ T) = (a*b).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hu⟩
      have hp := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hpos hk)
      have hc := hr.symm.of_dvd_left (Nat.dvd_factorial hp hu)
      exact ⟨hc.dvd_of_dvd_mul_right hd,hpos.ne'⟩
    · exact fun h => ⟨⟨dvd_mul_of_dvd_left h.1 k,(Nat.mul_pos hpos hk).ne'⟩,
        (Nat.le_of_dvd hpos h.1).trans hle⟩
  obtain ⟨q,hq,hpr⟩ := Nat.exists_infinite_primes (T+1)
  have he := affine_presieve_sub_U0_triprime_zero
    (L := fun u => Real.log u / Real.log U) ha hb hpr hab hle hq
    (by simp) (by dsimp only; rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast ha.ne_zero)
      (by exact_mod_cast hb.ne_zero),add_div])
  rw [hf,hs]
  rw [adjoin hpr hq hpos,boundedSqPresieve] at he
  have ht : (a*b).divisors.filter (fun d => d ≤ T) = (a*b).divisors :=
    filter_true_of_mem (fun _ hd => (Nat.le_of_dvd hpos (Nat.mem_divisors.mp hd).1).trans hle)
  rwa [ht] at he

end

#print axioms rough_remainder
#print axioms adjoin
#print axioms interior
end GoldbachZfcReduction.InteriorCounterexample
