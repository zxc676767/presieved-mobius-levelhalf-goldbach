import RoughPrimitive

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughClasses
noncomputable section
open Finset Real LevelHalf Paper7Cut ProgressionBridge BVCharacter RoughPrimitive
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg moebius_eq_zero_of_not_squarefree)
open scoped Classical

variable {X p d Y N : ℕ}

def batch (X p d Y N : ℕ) :=
  ∑ m ∈ (Ioc Y N).filter (fun m => d ∣ X-p*m), vonMangoldt m

theorem divide (hd : 0 < d) (hp : Nat.Coprime p d) (hx : Nat.Coprime d X) :
    ∃ a : ℕ, Nat.Coprime d a ∧ ∀ m : ℕ, p*m ≤ X → (d ∣ X-p*m ↔ Nat.ModEq d m a) := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime p d).mpr hp
  have hv : (p:ZMod d)⁻¹ * p = 1 := by rw [← hu.unit_spec,ZMod.inv_coe_unit,← Units.val_mul]; simp
  have hw : IsUnit ((p:ZMod d)⁻¹) := by
    rw [← hu.unit_spec,ZMod.inv_coe_unit]
    exact Units.isUnit _
  refine ⟨((p:ZMod d)⁻¹*X).val,?_,?_⟩
  · apply Nat.Coprime.symm
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact hw.mul ((ZMod.isUnit_iff_coprime X d).mpr hx.symm)
  intro m hm
  rw [← Nat.modEq_iff_dvd' hm,← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,
    Nat.cast_mul,ZMod.natCast_zmod_val]
  constructor
  · intro h
    rw [← h,← mul_assoc,hv,one_mul]
  · intro h
    rw [h,← mul_assoc,mul_comm (p:ZMod d),hv,one_mul]

theorem reduced (hy : Y ≤ N) (hn : p*N ≤ X) (hd : 0 < d)
    (hp : Nat.Coprime p d) (hx : Nat.Coprime d X) :
    |batch X p d Y N - ((N:ℝ)-Y) * localFactor X d| ≤ 2 * family N d := by
  obtain ⟨a,ha,he⟩ := divide hd hp hx
  have hs : (Icc 1 N).filter (fun m => Nat.ModEq d m a) =
      (Icc 1 Y).filter (fun m => Nat.ModEq d m a) ∪ (Ioc Y N).filter (fun m => d ∣ X-p*m) := by
    ext m
    simp only [mem_filter,mem_Icc,mem_union,mem_Ioc]
    constructor
    · rintro ⟨⟨hm,hN⟩,hc⟩
      rcases le_or_gt m Y with h|h
      · exact Or.inl ⟨⟨hm,h⟩,hc⟩
      · exact Or.inr ⟨⟨h,hN⟩,(he m ((Nat.mul_le_mul_left p hN).trans hn)).mpr hc⟩
    · rintro (⟨⟨hm,hY⟩,hc⟩|⟨⟨hm,hN⟩,hc⟩)
      · exact ⟨⟨hm,hY.trans hy⟩,hc⟩
      · exact ⟨⟨by omega,hN⟩,(he m ((Nat.mul_le_mul_left p hN).trans hn)).mp hc⟩
  have hu : prefixSum a d N = prefixSum a d Y + batch X p d Y N := by
    rw [prefixSum,hs,sum_union]
    · rfl
    · rw [disjoint_left]
      intro m hm hm'
      exact not_le_of_gt (mem_Ioc.mp (mem_filter.mp hm').1).1 (mem_Icc.mp (mem_filter.mp hm).1).2
  have h1 := BVCharacter.estimate hd ha (le_refl N)
  have h2 := BVCharacter.estimate hd ha hy
  rw [hu] at h1
  simp only [localFactor,if_pos ha,if_pos hx,abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem nonunit (hn : p*N ≤ X) (hd : 0 < d) (hd' : d ≤ N)
    (hp : Nat.Coprime p d) (hx : ¬ Nat.Coprime d X) :
    |batch X p d Y N - ((N:ℝ)-Y) * localFactor X d| ≤ 2 * log N := by
  obtain ⟨q,hq,hqd,hqx⟩ := BadModulus.common_prime hx
  have hqN := (Nat.le_of_dvd hd hqd).trans hd'
  have hN : 0 < N := hd.trans_le hd'
  have hh : ¬ Nat.Coprime q (q*N) :=
    fun h => (hq.coprime_iff_not_dvd.mp h) (dvd_mul_right _ _)
  rw [localFactor,if_neg hx,mul_zero,sub_zero,batch,abs_of_nonneg
    (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  apply le_trans (b:=log (↑(q*N:ℕ)))
  · apply BadModulus.psi_nonunit (Nat.mul_pos hq.pos hN) hh
    intro m hm
    obtain ⟨hm,hv⟩ := mem_filter.mp hm
    have hu := (mem_Ioc.mp hm).2
    have he := (Nat.mul_le_mul_left p hu).trans hn
    have hdv : q ∣ p*m := by
      have hv' := Nat.dvd_sub' hqx (dvd_trans hqd hv)
      rwa [Nat.sub_sub_self he] at hv'
    have hh' := (hp.of_dvd_right hqd).symm.dvd_of_dvd_mul_left hdv
    refine ⟨hu.trans (Nat.le_mul_of_pos_left _ hq.pos),?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr hh').trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  · rw [Nat.cast_mul,log_mul (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hN.ne')]
    linarith [log_le_log (by exact_mod_cast hq.pos : (0:ℝ) < q) (by exact_mod_cast hqN : (q:ℝ) ≤ N)]

end

#print axioms divide
#print axioms reduced
#print axioms nonunit
end GoldbachZfcReduction.RoughClasses
