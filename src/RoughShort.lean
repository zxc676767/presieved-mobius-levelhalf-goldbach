import RoughClasses
import RoughModuli

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughShort
noncomputable section
open Finset Real UniformTransfer RoughClasses RoughPrimitive LevelHalf
open WeightedPan Paper7Cut BVCharacter ProgressionBridge Paper7Series
open ArithmeticFunction (vonMangoldt moebius_eq_zero_of_not_squarefree)
open scoped Classical

def partialRow (X Y p N D : ℕ) :=
  ∑ m ∈ Ioc Y N, low (X-p*m) D * vonMangoldt m

def baseline (X D : ℕ) := ∑ d ∈ Icc 2 D, weight d * localFactor X d

def masked (X p d Y N : ℕ) :=
  if Squarefree d then batch X p d Y N else ((N:ℝ)-Y) * localFactor X d

variable {X Y p N D : ℕ}

theorem interchange (X Y p N D : ℕ) :
    partialRow X Y p N D = ∑ d ∈ Icc 2 D, weight d * masked X p d Y N := by
  simp only [partialRow,low,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  by_cases hs : Squarefree d
  · rw [masked,if_pos hs,batch,sum_filter,mul_sum]
    exact sum_congr rfl fun m _ => by split <;> simp
  · simp [weight,moebius_eq_zero_of_not_squarefree hs]

theorem single (he : Even X) (hp : p.Prime) (hy : Y ≤ N) (hn : p*N ≤ X)
    {d : ℕ} (hd : 2 ≤ d) (hdp : d < p) (hdn : d ≤ N) :
    |masked X p d Y N - ((N:ℝ)-Y)*localFactor X d| ≤
      2 * select (family N) d + 2 * log N := by
  have hd' : 0 < d := by omega
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd' hdp)
  have hf := RoughMoment.nonnegative (family_nonneg N d)
  have hl := log_natCast_nonneg N
  unfold masked
  split
  · rename_i hs
    by_cases hx : Nat.Coprime d X
    · have ho := Nat.coprime_two_right.mp (hx.of_dvd_right (even_iff_two_dvd.mp he))
      rw [select,if_pos ⟨hs,ho⟩]
      exact (RoughClasses.reduced hy hn hd' hc hx).trans (le_add_of_nonneg_right (by positivity))
    · exact (RoughClasses.nonunit hn hd' hdn hc hx).trans (le_add_of_nonneg_left (by positivity))
  · rw [sub_self,abs_zero]
    positivity

theorem bound (he : Even X) (hp : p.Prime) (hy : Y ≤ N) (hn : p*N ≤ X)
    (hd : D < p) (hu : D ≤ N) (hl : 1 ≤ log N) :
    |partialRow X Y p N D - ((N:ℝ)-Y)*baseline X D| ≤ cost N D (select (family N)) := by
  have hb : ((N:ℝ)-Y)*baseline X D =
      ∑ d ∈ Icc 2 D, weight d * (((N:ℝ)-Y)*localFactor X d) := by
    rw [baseline,mul_sum]
    exact sum_congr rfl fun d _ => mul_left_comm _ _ _
  rw [interchange,hb]
  apply (LevelHalf.compare D _ _).trans
  apply ProgressionBridge.aggregate hu hl
  intro d h
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact single he hp hy hn h1 (h2.trans_lt hd) (h2.trans hu)

theorem normalized {E F : ℝ} (he : Even X) (hp : p.Prime) (hy : Y ≤ N) (hn : p*N ≤ X)
    (hd : D < p) (hu : D ≤ N) (hl : 1 ≤ log N)
    (hc : cost N D (select (family N)) ≤ E) (hm : |baseline X D - singular X| ≤ F) :
    |partialRow X Y p N D - ((N:ℝ)-Y)*singular X| ≤ E + N*F := by
  have ht := (bound he hp hy hn hd hu hl).trans hc
  have hs : 0 ≤ (N:ℝ)-Y := sub_nonneg.mpr (by exact_mod_cast hy)
  have hf := (abs_nonneg _).trans hm
  have hh := mul_le_mul_of_nonneg_left hm hs
  rw [← abs_of_nonneg hs,← abs_mul,abs_of_nonneg hs,mul_sub] at hh
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  obtain ⟨h3,h4⟩ := abs_le.mp hh
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3,h4,mul_nonneg (Nat.cast_nonneg (α:=ℝ) Y) hf]

end

#print axioms interchange
#print axioms single
#print axioms bound
#print axioms normalized
end GoldbachZfcReduction.RoughShort
