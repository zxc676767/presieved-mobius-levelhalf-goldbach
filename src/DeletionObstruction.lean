import RichFromProgressions

/- Audit of the preamble to Paper 7, Theorem 1.3. The lower half of the
   claimed mass estimate alone would force a uniform linear bound for R. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DeletionObstruction
noncomputable section
open Finset Filter DeletedPowers Paper7Cut ModThree UniformTransfer PairGrowth Paper7Ordinary
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def kept (X : ℕ) := ∑ n ∈ Icc 1 (X-1), gzero X n

def Lower : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, Even X →
    (X:ℝ) - C*scale X 1 ≤ kept X

def Printed : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, Even X →
    |kept X - X| ≤ C*scale X 1

theorem nonneg (X : ℕ) : 0 ≤ R X :=
  sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

theorem loss {X : ℕ} (hx : 1 ≤ X) :
    R X ≤ (psi X-kept X)*Real.log X := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have hh : psi (X-1) ≤ psi X :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.sub_le X 1))
      (fun _ _ _ => vonMangoldt_nonneg)
  apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_right hh (kept X)) hl)
  rw [psi,kept,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  rw [gzero]
  split
  · next hz => simp [hz]
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (ProperMass.log_bound (by omega) (Nat.sub_le X i))
      vonMangoldt_nonneg

theorem extend {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ X : ℕ in atTop, Even X → R X ≤ C*X) : Linear := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let K := ∑ s ∈ Icc 1 N, R s
  have hk : 0 ≤ K := sum_nonneg fun s _ => nonneg s
  refine ⟨C+K,by positivity,fun X he => ?_⟩
  by_cases ht : N ≤ X
  · exact (hN X ht he).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk)
      (Nat.cast_nonneg _))
  by_cases hx : X = 0
  · simp [hx,R]
  have h1 : 1 ≤ X := by omega
  have h2 : R X ≤ K := single_le_sum (fun s _ => nonneg s) (mem_Icc.mpr ⟨h1,by omega⟩)
  exact (h2.trans (le_add_of_nonneg_left hc)).trans (le_mul_of_one_le_right
    (by positivity) (by exact_mod_cast h1))

theorem forces {B : ℝ} (hb : 0 ≤ B)
    (hpsi : ∀ᶠ X : ℕ in atTop, psi X - X ≤ B*scale X 1) (h : Lower) : Linear := by
  obtain ⟨C,hc,hC⟩ := h
  apply extend (by positivity : 0 ≤ B+C)
  filter_upwards [hpsi,hC,absorb 1] with X hp hg ht
  intro he
  obtain ⟨h9,hl,_⟩ := ht
  have h0 : 0 < Real.log X := by linarith
  have hm : psi X-kept X ≤ (B+C)*scale X 1 := by linarith only [hp,hg he]
  apply (loss (by omega : 1 ≤ X)).trans
  apply (mul_le_mul_of_nonneg_right hm h0.le).trans
  rw [scale,Real.rpow_one,mul_assoc,div_mul_cancel₀ _ h0.ne']

theorem no_lower (hp : Progressions) : ¬ Lower := by
  obtain ⟨B,hb,hB⟩ := PrefixPNT.all_prefixes hp 1 (by norm_num)
  exact fun h => RichFromProgressions.no_linear hp
    (forces hb (hB.mono (fun _ hv => (abs_le.mp hv).2)) h)

theorem conflict (hp : Progressions) : ¬ Printed := by
  rintro ⟨C,hc,hC⟩
  apply no_lower hp
  refine ⟨C,hc,?_⟩
  filter_upwards [hC] with X h
  intro he
  linarith only [(abs_le.mp (h he)).1]

theorem failures (hp : Progressions) (C : ℝ) (hc : 0 ≤ C) (N : ℕ) :
    ∃ X ≥ N, Even X ∧ kept X < (X:ℝ) - C*scale X 1 := by
  by_contra! h
  exact no_lower hp ⟨C,hc,eventually_atTop.mpr ⟨N,h⟩⟩

end

#print axioms nonneg
#print axioms loss
#print axioms extend
#print axioms forces
#print axioms no_lower
#print axioms conflict
#print axioms failures
end GoldbachZfcReduction.DeletionObstruction
