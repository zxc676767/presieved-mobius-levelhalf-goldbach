import Paper7FromSW

set_option autoImplicit false
namespace GoldbachZfcReduction.ConductorExact
noncomputable section
open Finset DirichletCharacter BVConductor
open scoped Classical
variable {q r s : ℕ}

theorem unit_cast (hr : r ∣ q) (x : (ZMod q)ˣ) (n : ℕ) (hx : (x:ZMod q) = n) :
    (ZMod.unitsMap hr x : ZMod r) = n := by
  change (ZMod.cast (x:ZMod q) : ZMod r) = _
  rw [hx,ZMod.cast_natCast hr]

theorem lift_unit [NeZero q] [NeZero r] (hr : r ∣ q) (hs : s ∣ q)
    (x : (ZMod r)ˣ) (hx : ZMod.unitsMap (Nat.gcd_dvd_left r s) x = 1) :
    ∃ y : (ZMod q)ˣ, ZMod.unitsMap hr y = x ∧ ZMod.unitsMap hs y = 1 := by
  let a := (x:ZMod r).val
  have ha : (x:ZMod r) = a := (ZMod.natCast_zmod_val _).symm
  have he : a ≡ 1 [MOD Nat.gcd r s] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [← unit_cast (Nat.gcd_dvd_left r s) x a ha,hx,Nat.cast_one,Units.val_one]
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder' he
  have h1 : (k:ZMod r) = (x:ZMod r) := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hk).trans ha.symm
  have h2 : (k:ZMod s) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk'
  have hu : k.Coprime r := (ZMod.isUnit_iff_coprime _ _).mp (h1.symm ▸ x.isUnit)
  have hv : k.Coprime s := (ZMod.isUnit_iff_coprime _ _).mp (h2.symm ▸ isUnit_one)
  have hl : k.Coprime (Nat.lcm r s) := (Nat.coprime_mul_iff_right.mpr ⟨hu,hv⟩).of_dvd_right
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hz := (ZMod.isUnit_iff_coprime _ _).mpr hl
  have hd := Nat.lcm_dvd hr hs
  obtain ⟨y,hy⟩ := ZMod.unitsMap_surjective hd hz.unit
  have hp : ∀ {d : ℕ} (h : d ∣ Nat.lcm r s), (ZMod.unitsMap (dvd_trans h hd) y : ZMod d) = k := by
    intro d h
    have ht : ZMod.unitsMap (dvd_trans h hd) y = ZMod.unitsMap h hz.unit := by
      rw [← hy,← MonoidHom.comp_apply,ZMod.unitsMap_comp]
    rw [ht]
    exact unit_cast h _ k hz.unit_spec
  exact ⟨y,Units.ext ((hp (Nat.dvd_lcm_left _ _)).trans h1),
    Units.ext ((hp (Nat.dvd_lcm_right _ _)).trans h2)⟩

theorem minimal [NeZero q] (hr : r ∣ q) (hs : s ∣ q)
    {χ : DirichletCharacter ℂ r} (hχ : IsPrimitive χ)
    {ψ : DirichletCharacter ℂ s} (he : changeLevel hr χ = changeLevel hs ψ) : r ∣ s := by
  letI : NeZero r := ⟨(Nat.pos_of_dvd_of_pos hr (NeZero.pos q)).ne'⟩
  have hf : FactorsThrough χ (Nat.gcd r s) := by
    apply (factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_left _ _)).mpr
    intro x hx
    obtain ⟨y,hy,hz⟩ := lift_unit hr hs x hx
    have hh := congrArg (fun f : DirichletCharacter ℂ q => f.toUnitHom y) he
    simp only [changeLevel_toUnitHom,MonoidHom.comp_apply,hy,hz,map_one] at hh
    exact hh
  have hh : χ.conductor ≤ Nat.gcd r s := Nat.sInf_le (s:=χ.conductorSet) hf
  rw [(isPrimitive_def χ).mp hχ] at hh
  have heq := Nat.le_antisymm hh (Nat.gcd_le_left _ (NeZero.pos r))
  exact dvd_trans (dvd_of_eq heq) (Nat.gcd_dvd_right r s)

theorem packet_lift [NeZero q] (hr : r ∣ q) {χ : DirichletCharacter ℂ r}
    (hχ : IsPrimitive χ) : packet (changeLevel hr χ) = ⟨r,χ⟩ := by
  let ξ := changeLevel hr χ
  have he : ξ = changeLevel ξ.conductor_dvd_level ξ.primitiveCharacter :=
    ξ.factorsThrough_conductor.eq_changeLevel
  have ha := minimal hr ξ.conductor_dvd_level hχ he
  have hb := minimal ξ.conductor_dvd_level hr ξ.primitiveCharacter_isPrimitive he.symm
  have hd : ξ.conductor = r := Nat.dvd_antisymm hb ha
  suffices ∀ (s : ℕ) (ψ : DirichletCharacter ℂ s) (hs : s ∣ q), s = r →
      changeLevel hr χ = changeLevel hs ψ → (⟨s,ψ⟩ : VaughanSieve.Index) = ⟨r,χ⟩ from
    this _ _ _ hd he
  rintro _ ψ hs rfl h
  have hψ := changeLevel_injective hs h
  rw [hψ]

theorem reindex [NeZero q] {B : Type} [AddCommMonoid B] (f : DirichletCharacter ℂ q → B) :
    (∑ χ, f χ) = ∑ r ∈ q.divisors, ∑ ψ ∈ primitive r, f (back q ⟨r,ψ⟩) := by
  have hinj : Function.Injective (@packet q) :=
    Function.LeftInverse.injective (g:=back q) recover
  have he : (univ : Finset (DirichletCharacter ℂ q)).image packet = q.divisors.sigma primitive := by
    ext p
    constructor
    · intro hp
      obtain ⟨χ,_,rfl⟩ := mem_image.mp hp
      exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩,
        mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
    · rcases p with ⟨r,ψ⟩
      intro hp
      obtain ⟨hr,hψ⟩ := mem_sigma.mp hp
      exact mem_image.mpr ⟨_,mem_univ _,packet_lift (Nat.mem_divisors.mp hr).1 (mem_filter.mp hψ).2⟩
  rw [sum_sigma' _ _ (fun r ψ => f (back q ⟨r,ψ⟩)),← he,sum_image hinj.injOn]
  refine sum_congr rfl fun χ _ => ?_
  change f χ = f (back q (packet χ))
  rw [recover]

end

#print axioms unit_cast
#print axioms lift_unit
#print axioms minimal
#print axioms packet_lift
#print axioms reindex
end GoldbachZfcReduction.ConductorExact
