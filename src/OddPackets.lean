import Paper7Conductors

set_option autoImplicit false
namespace GoldbachZfcReduction.OddPackets
noncomputable section
open Finset Filter DirichletCharacter BVConductor BVCharacter Paper7Conductors UniformTransfer SquareScales
open scoped ComplexConjugate Classical

variable {q r m : ℕ}

def eligible (D : ℕ) := (Icc 2 D).filter fun r => Squarefree r ∧ _root_.Odd r
def packetSum (x N r : ℕ) := ∑ χ ∈ primitive r, conj (χ x) * twist χ N
def field (x N D : ℕ) := ∑ r ∈ eligible D, (multiplier r:ℂ) * packetSum x N r

theorem inverse_primitive {χ : DirichletCharacter ℂ r} (h : IsPrimitive χ) :
    IsPrimitive χ⁻¹ := by
  have e := (χ⁻¹).factorsThrough_conductor.eq_changeLevel
  have h' : χ.FactorsThrough (χ⁻¹).conductor :=
    ⟨(χ⁻¹).conductor_dvd_level, ((χ⁻¹).factorsThrough_conductor.χ₀)⁻¹, by
      rw [map_inv,← e, inv_inv]⟩
  have hl : χ.conductor ≤ (χ⁻¹).conductor := Nat.sInf_le (s:=χ.conductorSet) h'
  rw [(isPrimitive_def _).mp h] at hl
  apply (isPrimitive_def _).mpr
  by_cases hr : r = 0
  · exact (conductor_eq_zero_iff_level_eq_zero.mpr hr).trans hr.symm
  exact Nat.le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (χ⁻¹).conductor_dvd_level) hl

theorem real_packet (x N r : ℕ) : conj (packetSum x N r) = packetSum x N r := by
  unfold packetSum
  rw [map_sum]
  refine sum_bij' (fun χ _ => χ⁻¹) (fun χ _ => χ⁻¹)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,inverse_primitive (mem_filter.mp h).2⟩)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,inverse_primitive (mem_filter.mp h).2⟩)
    (fun _ _ => inv_inv _) (fun _ _ => inv_inv _) ?_
  intro χ _
  simp only [twist, map_mul, map_sum, SieveGauss.inv_conj, Complex.conj_ofReal]

theorem packet_value {x : ℕ} (hc : Nat.Coprime r x) (N : ℕ) :
    packetSum x N r = (ConductorBias.bias x N r : ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime x r).mpr hc.symm
  rw [← Complex.conj_eq_iff_re.mp (real_packet x N r)]
  congr 1
  rw [packetSum,Complex.re_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [← hu.unit_spec,Paper4Spectrum.inverse]

theorem packet_zero {x : ℕ} (hc : ¬ Nat.Coprime r x) (N : ℕ) :
    packetSum x N r = 0 := by
  have hu : ¬ IsUnit (x : ZMod r) := fun h => hc ((ZMod.isUnit_iff_coprime x r).mp h).symm
  simp [packetSum, MulChar.map_nonunit _ hu]

theorem normalize {X : ℕ} (he : Even X) (A : ℝ) :
    (remainder X A : ℂ) =
      (Paper7Series.singular X : ℂ) * field X (X-2) (MovingScale.level X A) := by
  let D := MovingScale.level X A
  have hs : active X D ⊆ eligible D := fun r hr => mem_filter.mpr
    ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1,Paper7Conductors.odd he hr⟩
  rw [remainder,Complex.ofReal_mul,Complex.ofReal_sum,field,← sum_subset hs]
  · congr 1
    exact sum_congr rfl fun r hr => by
      rw [Complex.ofReal_mul,packet_value (mem_filter.mp hr).2.2]
  · intro r hr hn
    have hc : ¬ Nat.Coprime r X := fun h => hn (mem_filter.mpr
      ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1,h⟩)
    rw [packet_zero hc,mul_zero]

theorem count {r : ℕ} (hr : 0 < r) : (primitive r).card ≤ r := by
  refine le_trans ?_ (Nat.totient_le r)
  rw [← BVCharacter.size hr,← card_univ]
  exact card_le_card (subset_univ _)

theorem number (D : ℕ) : (eligible D).card ≤ D := by
  apply le_trans (card_le_card (filter_subset _ _))
  rw [Nat.card_Icc]
  omega

end

#print axioms inverse_primitive
#print axioms real_packet
#print axioms packet_value
#print axioms packet_zero
#print axioms normalize
#print axioms count
#print axioms number
end GoldbachZfcReduction.OddPackets
