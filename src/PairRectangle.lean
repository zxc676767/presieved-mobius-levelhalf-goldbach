import OddModuli

/- Ordered pairs from opposite reduced classes give a lower bound for
   the total Goldbach mass on even multiples of one fixed odd modulus. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.PairRectangle
noncomputable section
open Finset Paper7Cut
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def units (w : ℕ) := (range w).filter (fun a => Nat.Coprime w a)
def row (w a N : ℕ) := (Icc 1 N).filter (fun n => Odd n ∧ n % w = a)
def mass (w a N : ℕ) := ∑ n ∈ row w a N, vonMangoldt n
def targets (w N : ℕ) := (Icc 1 (2*N)).filter (fun s => w ∣ s ∧ Even s)
def cell (s n : ℕ) : ℝ := if n < s then vonMangoldt n * vonMangoldt (s-n) else 0

theorem pos (s n : ℕ) : 0 ≤ cell s n := by
  unfold cell
  split
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · exact le_rfl

theorem strip {w a N n : ℕ} (ha : a ∈ units w) (hn : n ∈ row w a N) :
    vonMangoldt n * mass w (w-a) N ≤ ∑ s ∈ targets w N, cell s n := by
  obtain ⟨ha',hc⟩ := mem_filter.mp ha
  have hr := mem_range.mp ha'
  obtain ⟨hi,ho,he⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hsub : (row w (w-a) N).image (fun k => n+k) ⊆ targets w N := by
    intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    obtain ⟨hk',hk1,hk2⟩ := mem_filter.mp hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk'
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_,ho.add_odd hk1⟩
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,he,hk2,Nat.add_sub_of_le hr.le,Nat.mod_self]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => pos s n))
  rw [mass,mul_sum,sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  apply le_of_eq
  refine sum_congr rfl fun k hk => ?_
  have hp := (mem_Icc.mp (mem_filter.mp hk).1).1
  rw [cell,if_pos (by omega),Nat.add_sub_cancel_left]

theorem regroup {w N : ℕ} :
    (∑ a ∈ units w, mass w a N * mass w (w-a) N) ≤ ∑ s ∈ targets w N, R s := by
  let F := fun n => ∑ s ∈ targets w N, cell s n
  have hf : ∀ n, 0 ≤ F n := fun n => sum_nonneg fun s _ => pos s n
  calc
    _ ≤ ∑ a ∈ units w, ∑ n ∈ row w a N, F n := by
      refine sum_le_sum fun a ha => ?_
      rw [mass,sum_mul]
      exact sum_le_sum fun _ hn => strip ha hn
    _ ≤ ∑ n ∈ Icc 1 N, F n := by
      simp only [row,sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun n _ => ?_
      by_cases ho : Odd n
      · simp only [ho,true_and,sum_ite_eq]
        split
        · exact le_rfl
        · exact hf n
      · simp [ho,hf n]
    _ ≤ _ := by
      unfold F
      rw [sum_comm]
      refine sum_le_sum fun s hs => ?_
      have h1 := (mem_Icc.mp (mem_filter.mp hs).1).1
      simp only [cell,← sum_filter,R]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hi',ht⟩ := mem_filter.mp hi
        exact mem_Icc.mpr ⟨(mem_Icc.mp hi').1,by omega⟩
      · exact fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

end

#print axioms pos
#print axioms strip
#print axioms regroup
end GoldbachZfcReduction.PairRectangle
