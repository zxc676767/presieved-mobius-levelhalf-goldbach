import LineWindow

set_option autoImplicit false
namespace GoldbachZfcReduction.LineOrigin
noncomputable section
open Finset Real Filter LineWindow
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def first (X p b L : ℕ) := L+1+((b:ZMod p)⁻¹*(X:ZMod p) - ↑(L+1:ℕ)).val
def point (X p b L j : ℕ) := first X p b L+p*j
def len (X p b L H : ℕ) := (H+p-first X p b L)/p

variable {X p b L H d j : ℕ}

theorem bounds (hp : 0 < p) (X b L : ℕ) :
    L < first X p b L ∧ first X p b L ≤ L+p := by
  haveI : NeZero p := ⟨hp.ne'⟩
  have h := ZMod.val_lt ((b:ZMod p)⁻¹*(X:ZMod p) - (↑(L+1:ℕ):ZMod p))
  unfold first
  omega

theorem congruence (hp : 0 < p) (hc : b.Coprime p) (X L : ℕ) :
    Nat.ModEq p (b * first X p b L) X := by
  haveI : NeZero p := ⟨hp.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime b p).mpr hc
  have hv : (b:ZMod p) * (b:ZMod p)⁻¹ = 1 := by
    rw [← hu.unit_spec,ZMod.inv_coe_unit,← Units.val_mul];simp
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,first,Nat.cast_add,ZMod.natCast_zmod_val,
    add_comm (↑(L+1:ℕ):ZMod p),sub_add_cancel,← mul_assoc,hv,one_mul]

theorem possible (hp : 0 < p) (hc : b.Coprime p) (hd : L < d)
    (hr : Nat.ModEq p (b*d) X) : ∃ j, d = point X p b L j := by
  have ht := (congruence hp hc X L).trans hr.symm
  have hh := ht.cancel_left_div_gcd hp
  rw [hc.symm.gcd_eq_one,Nat.div_one] at hh
  have he : first X p b L ≤ d := by
    by_contra! h
    have hv := (Nat.modEq_iff_dvd' h.le).mp hh.symm
    have := Nat.le_of_dvd (by omega : 0 < first X p b L-d) hv
    have := (bounds hp X b L).2
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' he).mp hh
  exact ⟨k,by unfold point;omega⟩

theorem index_iff (hp : 0 < p) :
    j < len X p b L H ↔ point X p b L j ≤ H := by
  rw [len,point,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hp,mul_comm (j+1),mul_add,mul_one]
  omega

theorem shape (hp : 0 < p) (hc : b.Coprime p) :
    (Ioc L H).filter (fun d => Nat.ModEq p (b*d) X) =
    (range (len X p b L H)).image (point X p b L) := by
  ext d
  rw [mem_filter,mem_Ioc,mem_image]
  constructor
  · rintro ⟨⟨hd,hh⟩,hr⟩
    obtain ⟨j,rfl⟩ := possible hp hc hd hr
    exact ⟨j,mem_range.mpr ((index_iff hp).mpr hh),rfl⟩
  rintro ⟨j,hj,rfl⟩
  refine ⟨⟨(bounds hp X b L).1.trans_le (Nat.le_add_right _ _),
    (index_iff hp).mp (mem_range.mp hj)⟩,?_⟩
  have ht : Nat.ModEq p (p*j) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rw [point,mul_add]
  simpa only [mul_zero,add_zero] using (congruence hp hc X L).add (ht.mul_left b)

theorem inject (hp : 0 < p) (X b L : ℕ) : Function.Injective (point X p b L) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)

end

#print axioms bounds
#print axioms congruence
#print axioms possible
#print axioms index_iff
#print axioms shape
#print axioms inject
end GoldbachZfcReduction.LineOrigin
