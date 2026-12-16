import OddPackets

set_option autoImplicit false
namespace GoldbachZfcReduction.OddPeriods
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales
open scoped ComplexConjugate Classical

variable {q r m : ℕ}

theorem turn [NeZero m] (ho : _root_.Odd m) (f : ZMod m → ℂ) (s : ℕ) :
    ∑ j ∈ range m, f (↑(2*(s+j):ℕ)) = ∑ x, f x := by
  have hu : IsUnit (2 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_right.mpr ho).symm
  have hv : (2:ZMod m)⁻¹ * 2 = 1 := by rw [← hu.unit_spec,ZMod.inv_coe_unit,← Units.val_mul]; simp
  have hw : (2:ZMod m) * 2⁻¹ = 1 := by rw [mul_comm,hv]
  refine sum_bij' (fun j _ => (↑(2*(s+j):ℕ):ZMod m))
    (fun x _ => ((2:ZMod m)⁻¹*x-s).val) (fun _ _ => mem_univ _)
    (fun _ _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    dsimp only
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,← mul_assoc,hv,one_mul,add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt (mem_range.mp hj)
  · intro x _
    dsimp only
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,ZMod.natCast_zmod_val,
      add_comm (s:ZMod m),sub_add_cancel,← mul_assoc,hw,one_mul]

theorem lift_product (hq : q ∣ q*r) (hr : r ∣ q*r)
    (ψ : DirichletCharacter ℂ q) (χ : DirichletCharacter ℂ r) (x : ℕ) :
    ψ x * conj (χ x) = (changeLevel hq ψ * (changeLevel hr χ)⁻¹) x := by
  rw [MulChar.mul_apply,SieveGauss.inv_conj]
  by_cases h : x.Coprime (q*r)
  · have hu := (ZMod.isUnit_iff_coprime _ _).mpr h
    rw [← hu.unit_spec,changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd,hu.unit_spec,
      ZMod.cast_natCast hq,ZMod.cast_natCast hr]
  · have hu : ¬ IsUnit (x:ZMod (q*r)) := fun t => h ((ZMod.isUnit_iff_coprime _ _).mp t)
    rw [MulChar.map_nonunit _ hu,zero_mul]
    by_cases h1 : x.Coprime q
    · have h2 : ¬ IsUnit (x:ZMod r) := fun t =>
        h (Nat.coprime_mul_iff_right.mpr ⟨h1,(ZMod.isUnit_iff_coprime _ _).mp t⟩)
      rw [MulChar.map_nonunit χ h2,map_zero,mul_zero]
    · rw [MulChar.map_nonunit ψ (fun e => h1 ((ZMod.isUnit_iff_coprime _ _).mp e)),zero_mul]

theorem distinct (hq : _root_.Odd q) (hr : _root_.Odd r) (hne : q ≠ r)
    {ψ : DirichletCharacter ℂ q} {χ : DirichletCharacter ℂ r}
    (hp : IsPrimitive ψ) (hc : IsPrimitive χ) (s : ℕ) :
    ∑ j ∈ range (q*r), ψ (↑(2*(s+j):ℕ)) * conj (χ (↑(2*(s+j):ℕ))) = 0 := by
  letI : NeZero (q*r) := ⟨by have := Nat.odd_iff.mp (hq.mul hr); omega⟩
  have ha := dvd_mul_right q r
  have hb := dvd_mul_left r q
  simp_rw [lift_product ha hb ψ χ]
  rw [turn (hq.mul hr)]
  apply MulChar.sum_eq_zero_of_ne_one
  rw [Ne,mul_inv_eq_one]
  exact fun h => hne (Nat.dvd_antisymm (ConductorExact.minimal ha hb hp h)
    (ConductorExact.minimal hb ha hc h.symm))

theorem same (hq : _root_.Odd q) (ψ χ : DirichletCharacter ℂ q) (s : ℕ) :
    ∑ j ∈ range q, ψ (↑(2*(s+j):ℕ)) * conj (χ (↑(2*(s+j):ℕ))) =
      if χ = ψ then (q.totient:ℂ) else 0 := by
  letI : NeZero q := ⟨by have := Nat.odd_iff.mp hq; omega⟩
  simp_rw [← SieveGauss.inv_conj,← MulChar.mul_apply]
  rw [turn hq]
  split
  · subst χ
    rw [mul_inv_cancel,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
  · rename_i h
    exact MulChar.sum_eq_zero_of_ne_one (fun e => h (mul_inv_eq_one.mp e).symm)

end

#print axioms turn
#print axioms lift_product
#print axioms distinct
#print axioms same
end GoldbachZfcReduction.OddPeriods
