import BVInduction

set_option autoImplicit false
namespace GoldbachZfcReduction.BVConductor
noncomputable section
open Finset DirichletCharacter BVCharacter
open scoped Classical
variable {q : ℕ}

def primitive (r : ℕ) : Finset (DirichletCharacter ℂ r) :=
  univ.filter IsPrimitive

def mass (X r : ℕ) := ∑ χ ∈ primitive r, peak X χ

def weight (X r : ℕ) := mass X r / r.totient

def packet (χ : DirichletCharacter ℂ q) : Σ r : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor,χ.primitiveCharacter⟩

def back (q : ℕ) (p : Σ r : ℕ, DirichletCharacter ℂ r) : DirichletCharacter ℂ q :=
  if h : p.1 ∣ q then changeLevel h p.2 else 1

theorem recover (χ : DirichletCharacter ℂ q) : back q (packet χ) = χ := by
  simp only [back,packet,dif_pos χ.conductor_dvd_level]
  exact χ.factorsThrough_conductor.eq_changeLevel.symm

theorem positive (X r : ℕ) : 0 ≤ mass X r :=
  sum_nonneg (fun _ _ => nonneg _ _)

theorem weight_pos (X r : ℕ) : 0 ≤ weight X r :=
  div_nonneg (positive X r) (Nat.cast_nonneg _)

theorem sum_packets (X : ℕ) (hq : 0 < q) :
    (∑ χ : DirichletCharacter ℂ q, peak X χ.primitiveCharacter) ≤
      ∑ r ∈ q.divisors, mass X r := by
  let S := (univ : Finset (DirichletCharacter ℂ q)).image packet
  have hinj : Function.Injective (@packet q) :=
    Function.LeftInverse.injective (g:=back q) recover
  have hs : S ⊆ q.divisors.sigma primitive := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,
      mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
  let f := fun p : Σ r : ℕ, DirichletCharacter ℂ r => peak X p.2
  have he := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun p _ _ => nonneg X p.2)
  rw [sum_sigma,show S = _ from rfl,sum_image hinj.injOn] at he
  exact he

theorem conductor_bound {X : ℕ} (hl : 1 ≤ Real.log X) (hq : 0 < q) (hu : q ≤ X) :
    family X q ≤ (∑ r ∈ q.divisors, mass X r) / q.totient + 3*(Real.log X)^2 := by
  have hp := Nat.totient_pos.mpr hq
  have he : (∑ χ : DirichletCharacter ℂ q, peak X χ) ≤
      ∑ χ : DirichletCharacter ℂ q, (peak X χ.primitiveCharacter + 3*(Real.log X)^2) := by
    refine sum_le_sum fun χ _ => ?_
    have h := BVInduction.lift_peak hl hq hu χ.conductor_dvd_level χ.primitiveCharacter
    have hu' : changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ :=
      χ.factorsThrough_conductor.eq_changeLevel.symm
    rwa [hu'] at h
  rw [sum_add_distrib,sum_const,card_univ,size hq,nsmul_eq_mul] at he
  rw [family,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [he,sum_packets X hq]

theorem multiples {X Q r : ℕ} (hl : 1 ≤ Real.log X) (hu : Q ≤ X) (hr : 0 < r) :
    (∑ q ∈ (Icc 1 Q).filter (fun q => r ∣ q), (q.totient:ℝ)⁻¹) ≤
      6*(Real.log X)^2 * (r.totient:ℝ)⁻¹ := by
  rw [DivisorTail.multiples 0 Q hr,Nat.zero_div,zero_add,
    show Ico 1 (Q/r+1) = Icc 1 (Q/r) by ext; simp [Nat.lt_succ_iff]]
  calc
    _ ≤ ∑ j ∈ Icc 1 (Q/r), (j.totient:ℝ)⁻¹ * (r.totient:ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      have hj' := Nat.totient_pos.mpr (show 0 < j from (mem_Icc.mp hj).1)
      have hr' := Nat.totient_pos.mpr hr
      rw [← mul_inv,← one_div,← one_div]
      exact (one_div_le_one_div_of_le (by positivity)
        (show (j.totient:ℝ)*r.totient ≤ (j*r).totient by
          exact_mod_cast Nat.totient_super_multiplicative j r))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (BVArithmetic.totient_sum hl ((Nat.div_le_self Q r).trans hu)) (by positivity)

end

#print axioms recover
#print axioms positive
#print axioms weight_pos
#print axioms sum_packets
#print axioms conductor_bound
#print axioms multiples
end GoldbachZfcReduction.BVConductor
