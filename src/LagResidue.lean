import LineOrigin

set_option autoImplicit false
namespace GoldbachZfcReduction.LagResidue
noncomputable section
open Finset Real Filter LineWindow
open scoped Classical

def start (d p g : ℕ) := ((p:ZMod g)⁻¹ * (-(d:ZMod g))).val

def idx (d p g j : ℕ) := start d p g + g*j

def len (d p g M : ℕ) := (M+g-(start d p g+1))/g

variable {d p g M i j : ℕ}

theorem bounds (hg : 0 < g) (d p : ℕ) : start d p g < g := by
  haveI : NeZero g := ⟨hg.ne'⟩
  exact ZMod.val_lt _

theorem divides (hg : 0 < g) (hc : p.Coprime g) (d : ℕ) :
    g ∣ d+p*start d p g := by
  haveI : NeZero g := ⟨hg.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime p g).mpr hc
  have hv : (p:ZMod g) * (p:ZMod g)⁻¹ = 1 := by
    rw [← hu.unit_spec,ZMod.inv_coe_unit,← Units.val_mul];simp
  rw [← Nat.modEq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff,Nat.cast_zero,Nat.cast_add,Nat.cast_mul,start,ZMod.natCast_zmod_val,
    ← mul_assoc,hv,one_mul,add_neg_cancel]

theorem possible (hg : 0 < g) (hc : p.Coprime g) (hd : g ∣ d+p*i) :
    ∃ j, i = idx d p g j := by
  have h0 : Nat.ModEq g (d+p*start d p g) 0 := Nat.modEq_zero_iff_dvd.mpr (divides hg hc d)
  have h1 : Nat.ModEq g (d+p*i) 0 := Nat.modEq_zero_iff_dvd.mpr hd
  have hh := ((h0.trans h1.symm).add_left_cancel' d).cancel_left_div_gcd hg
  rw [hc.symm.gcd_eq_one,Nat.div_one] at hh
  have he : start d p g ≤ i := by
    by_contra! h
    have hv := (Nat.modEq_iff_dvd' h.le).mp hh.symm
    have := Nat.le_of_dvd (by omega : 0 < start d p g-i) hv
    have := bounds hg d p
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' he).mp hh
  exact ⟨k,by unfold idx;omega⟩

theorem index_iff (hg : 0 < g) :
    j < len d p g M ↔ idx d p g j < M := by
  rw [len,idx,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hg,mul_comm (j+1),mul_add,mul_one]
  omega

theorem shape (hg : 0 < g) (hc : p.Coprime g) :
    (range M).filter (fun i => g ∣ d+p*i) =
      (range (len d p g M)).image (idx d p g) := by
  ext i
  rw [mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨hi,hg'⟩
    obtain ⟨j,rfl⟩ := possible hg hc hg'
    exact ⟨j,mem_range.mpr ((index_iff hg).mpr hi),rfl⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨(index_iff hg).mp (mem_range.mp hj),?_⟩
    rw [idx,mul_add,← add_assoc,mul_left_comm p g]
    exact dvd_add (divides hg hc d) (dvd_mul_right _ _)

theorem sum_eq (hg : 0 < g) (hc : p.Coprime g) (d M : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range M, if g ∣ d+p*i then f i else 0) =
      ∑ j ∈ range (len d p g M), f (idx d p g j) := by
  have hinj : Function.Injective (idx d p g) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel he)
  rw [← sum_filter,shape hg hc,sum_image hinj.injOn]

theorem linear (hg : 0 < g) (d p j : ℕ) :
    (d+p*idx d p g j)/g = (d+p*start d p g)/g + p*j := by
  rw [idx,mul_add,← add_assoc,mul_left_comm p g,Nat.add_mul_div_left _ _ hg]

end

#print axioms bounds
#print axioms divides
#print axioms possible
#print axioms index_iff
#print axioms shape
#print axioms sum_eq
#print axioms linear
end GoldbachZfcReduction.LagResidue
