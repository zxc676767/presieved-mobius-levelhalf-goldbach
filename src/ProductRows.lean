import RoughPrimeSum

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductRows
noncomputable section
open Finset Real Paper7PrimeRows PowerLengths RoughThin VaughanSieve VaughanBilinear
open scoped Classical

def slice (X Y p : ℕ) := (Ioc Y (stop X p)).filter (good X)
def raw (X Y : ℕ) (i : Index) :=
  block (active X Y) (active X Y) (fun _ => 1) (fun m => (log m:ℂ)) i (X-2)
def drift (X Y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  raw X Y ⟨q,χ⟩ - if χ = 1 then (RoughLength.length X Y : ℂ) else 0
def batch (X Y d : ℕ) :=
  ∑ p ∈ active X Y, ∑ m ∈ slice X Y p, if d ∣ X-p*m then log m else 0

variable {X Y p m q : ℕ}

theorem to_active (hp : p ∈ active X Y) (hm : m ∈ slice X Y p) : m ∈ active X Y := by
  obtain ⟨h,g⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans (Nat.div_le_div_left (bounds hp).1 (by omega))⟩,g⟩

theorem extent (hp : p ∈ active X Y) : 0 < p ∧ p ≤ X ∧ p*Y ≤ X := by
  obtain ⟨_,h,hy,hu,_⟩ := bounds hp
  exact ⟨h.pos,(Nat.le_mul_of_pos_right p (by omega : 0 < stop X p)).trans hu,
    (Nat.mul_le_mul_left p hy.le).trans hu⟩

theorem restrict (hp : p ∈ active X Y) :
    (active X Y).filter (fun m => p*m ≤ X-2) = slice X Y p := by
  ext m
  constructor
  · intro h
    obtain ⟨hm,hu⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(bounds hm).1,
      (Nat.le_div_iff_mul_le (extent hp).1).mpr (by rwa [mul_comm])⟩,(mem_filter.mp hm).2⟩
  intro hm
  exact mem_filter.mpr ⟨to_active hp hm,(PowerLift.extent hp (mem_filter.mp hm).1).1⟩

theorem rows (X Y : ℕ) (χ : DirichletCharacter ℂ q) :
    raw X Y ⟨q,χ⟩ = ∑ p ∈ active X Y, ∑ m ∈ slice X Y p, χ ↑(p*m) * (log m:ℂ) := by
  unfold raw block
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter,restrict hp]
  exact sum_congr rfl fun m _ => by simp only [Nat.cast_mul,map_mul,one_mul]; ring

theorem factor (X Y : ℕ) (χ : DirichletCharacter ℂ q) :
    raw X Y ⟨q,χ⟩ = ∑ p ∈ active X Y, χ p * (∑ m ∈ slice X Y p, χ m * (log m:ℂ)) := by
  simp only [rows,Nat.cast_mul,map_mul,mul_sum,mul_assoc]

theorem centered (hq : 0 < q) (hc : Nat.Coprime q X) (Y : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, χ (X:ZMod q)⁻¹ * drift X Y χ) =
      ((q.totient:ℝ) * (batch X Y q - RoughLength.length X Y * LevelHalf.localFactor X q) : ℝ) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime X q).mpr hc.symm
  have hi : IsUnit (X:ZMod q)⁻¹ := by
    rw [← hu.unit_spec,ZMod.inv_coe_unit]
    exact Units.isUnit _
  have hh : (∑ χ : DirichletCharacter ℂ q, χ (X:ZMod q)⁻¹ * raw X Y ⟨q,χ⟩) =
      (q.totient:ℂ) * batch X Y q := by
    simp only [rows,batch,mul_sum,Complex.ofReal_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    have ht := (PowerLift.extent hp (mem_filter.mp hm).1).1.trans (Nat.sub_le X 2)
    have he : (↑(p*m) : ZMod q) = ↑X ↔ q ∣ X-p*m := by
      rw [ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' ht]
    by_cases h : q ∣ X-p*m
    · rw [if_pos (he.mpr h).symm,if_pos h]
    · rw [if_neg (Ne.symm (mt he.mp h)),if_neg h,zero_mul,Complex.ofReal_zero,mul_zero]
  simp only [drift,mul_sub,sum_sub_distrib,mul_ite,mul_zero]
  rw [hh,sum_ite_eq',if_pos (mem_univ _),MulChar.one_apply hi,one_mul]
  have hn : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  simp only [LevelHalf.localFactor,if_pos hc,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_inv]
  rw [← mul_assoc,mul_comm (q.totient:ℂ) (RoughLength.length X Y:ℂ),mul_assoc,
    mul_inv_cancel₀ hn,mul_one]

end

#print axioms to_active
#print axioms extent
#print axioms restrict
#print axioms rows
#print axioms factor
#print axioms centered
end GoldbachZfcReduction.ProductRows
