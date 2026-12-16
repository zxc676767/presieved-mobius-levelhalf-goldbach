import DualSquare

set_option autoImplicit false
namespace GoldbachZfcReduction.DualCounting
noncomputable section
open scoped Classical
open Finset Real Paper7Series

def segment (L T : ℕ) := (Ioc L T).filter Even
def half (T : ℕ) := (T+1)/2
def block (T : ℕ) := segment (half T) T

theorem subset (L T : ℕ) : segment L T ⊆ Icc 1 T := by
  intro X hx
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact mem_Icc.mpr ⟨by omega,hb⟩

theorem inside {X T : ℕ} (hx : X ∈ block T) : T ≤ 2*X ∧ X ≤ T ∧ Even X := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_Ioc.mp h1
  unfold half at ha
  exact ⟨by omega,hb,h2⟩

theorem width {T : ℕ} (ht : 16 ≤ T) : T ≤ 8*(block T).card := by
  let L := half T
  have hh : block T = (Icc (L+1) T).filter (fun X => 2 ∣ X) := by
    ext X
    simp only [block,segment,mem_filter,mem_Ioc,mem_Icc,even_iff_two_dvd,L]
    omega
  have hg := DivisorTail.multiples L T (by decide : 0 < (2:ℕ)) (fun _ => (1:ℝ))
  rw [← hh] at hg
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_inj] at hg
  unfold L half at hg
  omega

theorem mass {T : ℕ} (ht : 16 ≤ T) :
    (T:ℝ)^2/16 ≤ ∑ X ∈ block T, (X:ℝ) := by
  have h : (T:ℝ) ≤ 8*(block T).card := by exact_mod_cast width ht
  have hh : ∑ _X ∈ block T, ((T:ℝ)/2) ≤ ∑ X ∈ block T, (X:ℝ) :=
    sum_le_sum fun X hx => (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by rw [mul_comm]; exact_mod_cast (inside hx).1)
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) T)]

theorem many {T : ℕ} {s : Finset ℕ} {u : ℝ} (ht : 0 < T) (hu : 0 ≤ u)
    (hs : s ⊆ block T) (h : u*T ≤ ∑ X ∈ s, singular X) :
    (u^2/DualSquare.J)*T ≤ s.card := by
  have hh : (∑ X ∈ s, singular X)^2 ≤ (s.card:ℝ) * ∑ X ∈ s, singular X ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) singular
  have hj := DualSquare.pos
  have hh' := (pow_le_pow_left₀ (by positivity) h 2).trans hh
  have hb := (sum_le_sum_of_subset_of_nonneg (hs.trans (subset _ _)) (fun _ _ _ =>
    sq_nonneg _)).trans (DualSquare.second T)
  have hv := hh'.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,div_le_iff₀ hj]
  apply le_of_mul_le_mul_right _ (by exact_mod_cast ht : (0:ℝ) < T)
  linarith only [hv]

def fraction (c K : ℝ) := (c/(32*(K+c)))^2 / DualSquare.J

theorem density {T : ℕ} (ht : 16 ≤ T) {K c : ℝ} (hk : 0 < K) (hc : 0 < c)
    (f : ℕ → ℝ) (hup : ∀ X ∈ block T, f X ≤ K * singular X * X)
    (hlo : -(c/32)*(T:ℝ)^2 ≤ ∑ X ∈ block T, f X) :
    fraction c K*T ≤ ((block T).filter fun X => -(c*singular X*X) ≤ f X).card := by
  let P := fun X : ℕ => -(c*singular X*X) ≤ f X
  have h : ∑ X ∈ block T, (f X + c*X) ≤ (K+c)*T * ∑ X ∈ (block T).filter P, singular X := by
    rw [sum_filter,mul_sum]
    refine sum_le_sum fun X hx => ?_
    have hs := Paper7Series.positive X
    have hs' : 0 ≤ singular X := by linarith
    have hv := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hs)
      (Nat.cast_nonneg (α:=ℝ) X)
    split
    · have hu := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (inside hx).2.1)
        (by positivity : 0 ≤ (K+c)*singular X)
      linarith only [hup X hx,hv,hu]
    · rename_i hg
      have hu : f X < -(c*singular X*X) := lt_of_not_ge hg
      linarith only [hu,hv]
  rw [sum_add_distrib,← mul_sum] at h
  have ht' : 0 < T := by omega
  apply many ht' (by positivity) (filter_subset _ _)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by exact_mod_cast ht' : (0:ℝ) < T)
  change c*T*T ≤ (∑ X ∈ (block T).filter P, singular X) * _ * _
  linarith only [h,hlo,mul_le_mul_of_nonneg_left (mass ht) hc.le]

end

#print axioms subset
#print axioms inside
#print axioms width
#print axioms mass
#print axioms many
#print axioms density
end GoldbachZfcReduction.DualCounting
