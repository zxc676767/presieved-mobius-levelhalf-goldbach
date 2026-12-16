import ProductLift
import ProductMoment

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductPackets
noncomputable section
open Finset Filter Real UniformTransfer ProductLift ProductRows ProductMoment
open BVConductor RoughPrimitive DirichletCharacter
open scoped Classical

def cost (X Y Q r : ℕ) := select (ProductMoment.size X Y) r + r.totient * fee X Y Q r
def budget (X Y Q q : ℕ) := (∑ r ∈ q.divisors, cost X Y Q r) / q.totient

variable {X Y Q q : ℕ}

theorem nonnegative (X Y Q r : ℕ) : 0 ≤ cost X Y Q r := by
  have h : 0 ≤ fee X Y Q r := by unfold fee; split <;> positivity
  exact add_nonneg (RoughMoment.nonnegative (ProductMoment.pos ..)) (by positivity)

theorem pos (X Y Q q : ℕ) : 0 ≤ budget X Y Q q :=
  div_nonneg (sum_nonneg fun _ _ => nonnegative ..) (Nat.cast_nonneg _)

theorem packet_bound (hq : 0 < q) (hu : q ≤ Q) (hv : Q ≤ X) (hl : 1 ≤ log X)
    (hy : 0 < Y) (hs : Squarefree q ∧ _root_.Odd q) :
    (∑ χ : DirichletCharacter ℂ q, ‖drift X Y χ‖) ≤ ∑ r ∈ q.divisors, cost X Y Q r := by
  let S := (univ : Finset (DirichletCharacter ℂ q)).image packet
  have hinj : Function.Injective (@packet q) :=
    Function.LeftInverse.injective (g:=back q) recover
  have hsub : S ⊆ q.divisors.sigma primitive := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,
      mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
  let f := fun p : Σ r : ℕ, DirichletCharacter ℂ r => ‖drift X Y p.2‖ + fee X Y Q p.1
  have hf (r : ℕ) : 0 ≤ fee X Y Q r := by unfold fee; split <;> positivity
  have he := sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun p _ _ => add_nonneg (norm_nonneg _) (hf _))
  rw [sum_sigma,show S = _ from rfl,sum_image hinj.injOn] at he
  apply le_trans _ (he.trans _)
  · refine sum_le_sum fun χ _ => ?_
    have hd := difference hq hu hv hl hy χ.conductor_dvd_level χ.primitiveCharacter
    have ht : changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ :=
      χ.factorsThrough_conductor.eq_changeLevel.symm
    rw [ht] at hd
    exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hd)
  refine sum_le_sum fun r hr => ?_
  have hd := (Nat.mem_divisors.mp hr).1
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hc : (primitive r).card ≤ r.totient := by
    simpa only [card_univ,BVCharacter.size hp] using card_le_card (subset_univ (primitive r))
  simp only [f,cost,select,if_pos (RoughModuli.inherited hs hd),ProductMoment.size,
    sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf _))

theorem single (hq : 0 < q) (hu : q ≤ Q) (hv : Q ≤ X) (hl : 1 ≤ log X)
    (hy : 0 < Y) (hs : Squarefree q ∧ _root_.Odd q) (hc : Nat.Coprime q X) :
    |batch X Y q - RoughLength.length X Y * LevelHalf.localFactor X q| ≤ budget X Y Q q := by
  have hp := Nat.totient_pos.mpr hq
  rw [budget,le_div_iff₀ (by positivity),mul_comm]
  have hh := congrArg norm (centered hq hc Y)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  rw [← hh]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (packet_bound hq hu hv hl hy hs)
  refine sum_le_sum fun χ _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem collect (hl : 1 ≤ log X) (hu : Q ≤ X) (Y : ℕ) :
    (∑ q ∈ Icc 1 Q, budget X Y Q q) ≤
      6*(log X)^2 * ((∑ r ∈ Icc 1 Q, select (mean X Y) r) +
        (Q/Y:ℕ)*(6*WeightedPan.dual X Y*(log X)^2)) := by
  have he : ∑ r ∈ Icc 1 Q, fee X Y Q r = (Q/Y:ℕ)*(6*WeightedPan.dual X Y*(log X)^2) := by
    have hv : (Icc 1 Q).filter (fun r => r ≤ Q/Y) = Icc 1 (Q/Y) := by
      ext r
      simp only [mem_filter,mem_Icc]
      have := Nat.div_le_self Q Y
      omega
    simp only [fee,← sum_filter,hv,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [← he,← sum_add_distrib,mul_sum]
  unfold budget
  rw [RoughModuli.interchange]
  refine sum_le_sum fun r hr => ?_
  have hp := Nat.totient_pos.mpr (show 0 < r from (mem_Icc.mp hr).1)
  apply (mul_le_mul_of_nonneg_left (multiples hl hu (show 0 < r from (mem_Icc.mp hr).1))
    (nonnegative X Y Q r)).trans
  simp only [cost,select,mean,div_eq_mul_inv]
  split <;> apply le_of_eq <;> field_simp <;> ring

end

#print axioms nonnegative
#print axioms pos
#print axioms packet_bound
#print axioms single
#print axioms collect
end GoldbachZfcReduction.ProductPackets
