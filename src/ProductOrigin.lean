import ProductLine

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductOrigin
noncomputable section
open Finset Real Paper7PrimeRows ProductFlip ProductLine Paper7Cut
open scoped Classical

/-- The first possible m above Y in the parity-compatible congruence class. -/
def first (X Y e p : ℕ) :=
  Y+1+((p:ZMod (2*e))⁻¹*((X:ZMod (2*e))-e)-↑(Y+1:ℕ)).val

def atIndex (X Y e p j : ℕ) := first X Y e p + 2*e*j
def indices (X Y D e p : ℕ) :=
  (Icc 0 ((X-1)/(2*p*e))).filter fun j => atIndex X Y e p j ∈ support X Y e p D

variable {X Y e p m D j : ℕ}

theorem locate (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y)
    (hm : m ∈ support X Y e p D) :
    ∃ j ∈ indices X Y D e p, atIndex X Y e p j = m := by
  have h0 : 0 < 2*e := by positivity
  haveI : NeZero (2*e) := ⟨h0.ne'⟩
  have hpp := (mem_filter.mp hp).2
  have hl := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  obtain ⟨hd,_,ha,_,_,ho,hc⟩ := arithmetic hx he hp hm
  have hpe := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).1
  have hu := (ZMod.isUnit_iff_coprime p (2*e)).mpr (Nat.coprime_mul_iff_right.mpr
    ⟨(hpp.1.coprime_iff_not_dvd.mpr hpp.2).of_dvd_right (even_iff_two_dvd.mp hx),hpe⟩)
  have hv : (p:ZMod (2*e))⁻¹ * p = 1 := by
    rw [← hu.unit_spec,ZMod.inv_coe_unit,← Units.val_mul]; simp
  obtain ⟨k,hk⟩ := ho
  let j := (m-(Y+1))/(2*e)
  let r := (m-(Y+1))%(2*e)
  have hmr : Y+1+r+2*e*j = m := by
    have h : r+2*e*j = m-(Y+1) := Nat.mod_add_div _ _
    omega
  have heq : X = p*m+e+(2*e)*k := by rw [← ha,hk]; ring
  have hz : (↑(2*e:ℕ):ZMod (2*e)) = 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr dvd_rfl
  have ha' : (X:ZMod (2*e))-e = p*m := by
    rw [heq,Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero,Nat.cast_add,Nat.cast_mul,add_sub_cancel_right]
  have hr : (m:ZMod (2*e)) - ↑(Y+1:ℕ) = r := by
    have h := congrArg (fun a : ℕ => (a:ZMod (2*e))) hmr
    push_cast at h hz
    rw [hz,zero_mul,add_zero] at h
    rw [← h,Nat.cast_add,Nat.cast_one]; ring
  have hid : atIndex X Y e p j = m := by
    rw [atIndex,first,ha',← mul_assoc,hv,one_mul,hr,ZMod.val_natCast_of_lt (show r < 2*e from Nat.mod_lt _ h0)]
    exact hmr
  have hp' := hpp.1.pos
  have ht : 2*p*e*j < X := by
    have hh : p*m = p*(Y+1+r)+2*p*e*j := by
      calc
        _ = p*(Y+1+r+2*e*j) := congrArg (p*·) hmr.symm
        _ = _ := by ring
    have hpos : 0 < e*((X-p*m)/e) := Nat.mul_pos he (by omega)
    omega
  refine ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,?_⟩,by rw [hid]; exact hm⟩,hid⟩
  rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
  omega

theorem reverse (he : 0 < e) (hm : atIndex X Y e p j ∈ support X Y e p D) :
    d X p e (atIndex X Y e p j) = d X p e (first X Y e p)-2*p*j := by
  have ha := (mem_filter.mp hm).2.2.1
  have hq : p*atIndex X Y e p j = p*first X Y e p + e*(2*p*j) := by unfold atIndex; ring
  have hh : X-p*first X Y e p = X-p*atIndex X Y e p j + e*(2*p*j) := by omega
  rw [d,d,hh,Nat.add_mul_div_left _ _ he,Nat.add_sub_cancel]

theorem enumerate (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y) (D : ℕ) :
    (indices X Y D e p).image (atIndex X Y e p) = support X Y e p D := by
  ext m
  rw [mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (mem_filter.mp hj).2
  exact locate hx he hp

theorem inject (X Y p : ℕ) (he : 0 < e) : Function.Injective (atIndex X Y e p) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*e) (Nat.add_left_cancel h)

end

#print axioms locate
#print axioms reverse
#print axioms enumerate
#print axioms inject
end GoldbachZfcReduction.ProductOrigin
