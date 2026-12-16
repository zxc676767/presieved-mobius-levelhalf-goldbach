import PsiIdentity

set_option autoImplicit false
namespace GoldbachZfcReduction.PsiColumns
noncomputable section
open Finset Filter Real LogMoment MertensIdentity CoprimeKernel PsiIdentity

def tail (D d : ℕ) := if D < d then mu d / (d:ℝ) else 0

def scaled (f : ℕ → ℝ) (d : ℕ) := (d:ℝ) * f d

theorem prefixes {D X : ℕ} {E : ℝ} (he : 0 ≤ E)
    (h : ∀ t : ℕ, D ≤ t → t ≤ X → |ordinary t| ≤ E) (t : ℕ) (ht : t ≤ X) :
    |partialSum (tail D) t| ≤ 2*E := by
  by_cases hd : D ≤ t
  · have heq : partialSum (tail D) t = ordinary t - ordinary D := by
      unfold partialSum tail ordinary mu
      rw [← sum_filter,← sum_sdiff_eq_sub (Icc_subset_Icc_right hd)]
      congr 1
      ext d
      simp only [mem_filter,mem_sdiff,mem_Icc]
      omega
    rw [heq]
    refine (abs_sub _ _).trans ?_
    linarith [h t hd ht,h D le_rfl (hd.trans ht)]
  · have hz : partialSum (tail D) t = 0 := by
      apply sum_eq_zero
      intro d hd'
      have := (mem_Icc.mp hd').2
      exact if_neg (by omega : ¬ D < d)
    rw [hz,abs_zero]
    positivity

theorem abel {f : ℕ → ℝ} {E : ℝ} (n : ℕ) (hf : ∀ t ≤ n, |partialSum f t| ≤ E) :
    |partialSum (scaled f) n - n * partialSum f n| ≤ n * E := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have hv := ih fun t ht => hf t (by omega)
    have hs : partialSum (scaled f) (n+1) - (↑(n+1:ℕ):ℝ) * partialSum f (n+1) =
        partialSum (scaled f) n - n * partialSum f n - partialSum f n := by
      unfold partialSum
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
      unfold scaled
      rw [Nat.cast_succ]
      ring
    rw [hs,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub _ _).trans (add_le_add hv (hf n (by omega)))

theorem scaled_bound {f : ℕ → ℝ} {E : ℝ} {n : ℕ}
    (hf : ∀ t ≤ n, |partialSum f t| ≤ E) :
    |partialSum (scaled f) n| ≤ 2*E*n := by
  have h := abel n hf
  have ht := mul_le_mul_of_nonneg_left (hf n le_rfl) (Nat.cast_nonneg (α:=ℝ) n)
  rw [← Nat.abs_cast (α:=ℝ) n,← abs_mul,Nat.abs_cast] at ht
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def column (X D k : ℕ) := ∑ d ∈ Icc 1 (X/k), if D < d then cell X d k else 0

theorem formula (X D k : ℕ) :
    column X D k = partialSum (scaled (tail D)) (X/k) * A X -
      moment (scaled (tail D)) (X/k) - (X:ℝ)/k * partialSum (tail D) (X/k) := by
  unfold column partialSum moment
  rw [sum_mul,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hp : (d:ℝ) ≠ 0 := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1).ne'
  unfold scaled tail cell
  split_ifs
  · rw [mul_div_cancel₀ _ hp]
    ring
  · ring

theorem bound {X D k : ℕ} {E : ℝ} (hl : 1 ≤ log X) (he : 0 ≤ E)
    (h : ∀ t : ℕ, D ≤ t → t ≤ X → |ordinary t| ≤ E) (hk : k ∈ Icc 1 X) :
    |column X D k| ≤ (18*E*X*log X) * (k:ℝ)⁻¹ := by
  have hq : 1 ≤ X/k := (Nat.le_div_iff_mul_le (mem_Icc.mp hk).1).mpr
    (by simpa using (mem_Icc.mp hk).2 : 1*k ≤ X)
  have hu := Nat.div_le_self X k
  have hc : (↑(X/k:ℕ):ℝ) ≤ (X:ℝ)/k := Nat.cast_div_le
  have hg : 0 ≤ log X := by linarith
  have ht : ∀ t ≤ X/k, |partialSum (scaled (tail D)) t| ≤ 4 * E * ((X:ℝ)/k) := by
    intro t hn
    apply (scaled_bound (fun i hi => prefixes he h i (hi.trans (hn.trans hu)))).trans
    rw [show 2*(2*E) = 4*E by ring]
    exact mul_le_mul_of_nonneg_left ((show (t:ℝ) ≤ (↑(X/k:ℕ):ℝ) by exact_mod_cast hn).trans hc)
      (by positivity)
  have hv := variation (by norm_num : 1 ≤ (1:ℕ)) hq (fun t ht' => ht t (mem_Icc.mp ht').2)
  have hx := log_le_log (show (0:ℝ) < (↑(X/k:ℕ):ℝ) by exact_mod_cast hq)
    (show (↑(X/k:ℕ):ℝ) ≤ X by exact_mod_cast hu)
  have hm := hv.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [show moment (scaled (tail D)) 1 = 0 by simp [moment],sub_zero] at hm
  have ha := mul_le_mul (ht _ le_rfl) (A_bound hl) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ha
  have hb := mul_le_mul_of_nonneg_left (prefixes he h _ hu) (show 0 ≤ (X:ℝ)/k by positivity)
  have hb' := mul_le_mul_of_nonneg_left hl (show 0 ≤ (X:ℝ)/k*(2*E) by positivity)
  rw [← abs_of_nonneg (show 0 ≤ (X:ℝ)/k by positivity),← abs_mul,abs_of_nonneg (show 0 ≤ (X:ℝ)/k by positivity)] at hb
  rw [formula]
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add ha hm)) hb).trans
  simp only [div_eq_mul_inv] at *
  linarith only [hb']

end

#print axioms prefixes
#print axioms abel
#print axioms scaled_bound
#print axioms formula
#print axioms bound
end GoldbachZfcReduction.PsiColumns
