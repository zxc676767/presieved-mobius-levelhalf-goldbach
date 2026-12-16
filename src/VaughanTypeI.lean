import VaughanBilinear
import VaughanPolya

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanTypeI
noncomputable section
open Finset VaughanSieve VaughanBilinear VaughanPolya BVConductor BVMean
open scoped Classical

def proper (Q : ℕ) : Finset Index := (Icc 2 Q).sigma primitive

def mass (s : Finset ℕ) (a : ℕ → ℂ) : ℝ := ∑ m ∈ s, ‖a m‖

def average (Q X : ℕ) (s : Finset ℕ) (a b : ℕ → ℂ) :=
  ∑ i ∈ proper Q, wt i * maximal X s (Icc 1 X) a b i

theorem primitive_count {q : ℕ} (hq : 0 < q) : (primitive q).card ≤ q.totient := by
  simpa only [card_univ,BVCharacter.size hq] using card_le_card (subset_univ (primitive q))

theorem total_weight (Q : ℕ) : (∑ i ∈ family Q, wt i) ≤ (Q:ℝ)^2 := by
  rw [family,sum_sigma]
  refine (sum_le_card_nsmul _ _ (Q:ℝ) ?_).trans ?_
  · intro q hq
    have h := mem_Icc.mp hq
    have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr h.1
    simp only [wt,sum_const,nsmul_eq_mul]
    have he := mul_le_mul_of_nonneg_right
      (show ((primitive q).card:ℝ) ≤ q.totient by exact_mod_cast primitive_count h.1)
      (by positivity : (0:ℝ) ≤ q/q.totient)
    rw [mul_div_cancel₀ _ hp.ne'] at he
    exact he.trans (by exact_mod_cast h.2)
  · simp [Nat.card_Icc,nsmul_eq_mul,pow_two]

theorem subset (Q : ℕ) : proper Q ⊆ family Q := by
  intro i hi
  simp only [proper,family,mem_sigma,mem_Icc] at hi ⊢
  exact ⟨⟨by omega,hi.1.2⟩,hi.2⟩

theorem raw_bound (X : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    raw X χ ≤ X * Real.log X := by
  apply sup'_le
  intro y hy
  have hy' : y ≤ X := Nat.le_of_lt_succ (mem_range.mp hy)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Real.log X) ?_).trans ?_)
  · intro n hn
    have hd := mem_Icc.mp hn
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hd.1) (by exact_mod_cast hd.2.trans hy')))
  · rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hy') (Real.log_natCast_nonneg _)

/-- Only conductor one is excluded from the oscillating family. -/
theorem separate (X : ℕ) {Q : ℕ} (hq : 0 < Q) :
    T X Q ≤ X * Real.log X + ∑ i ∈ proper Q, wt i * raw X i.2 := by
  have he : Icc 1 Q = insert 1 (Icc 2 Q) := by
    ext r; simp only [mem_insert,mem_Icc]; omega
  rw [target,family,proper,sum_sigma,sum_sigma,he,sum_insert (by simp)]
  refine add_le_add ?_ le_rfl
  simp only [wt,Nat.totient_one,Nat.cast_one,div_one,one_mul]
  refine (sum_le_card_nsmul _ _ _ fun χ _ => raw_bound X χ).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
    (by exact_mod_cast (show (primitive 1).card ≤ 1 by simpa using primitive_count (q:=1) (by decide)))

theorem restrict_row {X y m : ℕ} (hy : y ≤ X) (hm : 0 < m) (a b : ℕ → ℂ) (i : Index) :
    (∑ n ∈ Icc 1 X, if m*n ≤ y then (a m * i.2 m) * (b n * i.2 n) else 0) =
    (a m * i.2 m) * line (Icc 1 (y/m)) b i := by
  have he : (Icc 1 X).filter (fun n => m*n ≤ y) = Icc 1 (y/m) := by
    ext n
    simp only [mem_filter,mem_Icc, Nat.mul_comm m n]
    rw [← Nat.le_div_iff_mul_le hm]
    have hd := (Nat.div_le_self y m).trans hy
    omega
  rw [← sum_filter,he,line,mul_sum]

theorem row_bound {X : ℕ} {s : Finset ℕ} (hs : ∀ m ∈ s, 0 < m)
    (a b : ℕ → ℂ) (i : Index) {B : ℝ} (hb : ∀ u ≤ X, ‖line (Icc 1 u) b i‖ ≤ B) :
    maximal X s (Icc 1 X) a b i ≤ mass s a * B := by
  apply sup'_le
  intro y hy
  have h : y ≤ X := Nat.le_of_lt_succ (mem_range.mp hy)
  rw [block,mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [restrict_row h (hs m hm),norm_mul,norm_mul]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (i.2.norm_le_one _))
    (hb _ ((Nat.div_le_self y m).trans h)) (norm_nonneg _) (norm_nonneg _)

theorem flat {Q X : ℕ} {s : Finset ℕ} (hs : ∀ m ∈ s, 0 < m)
    (a b : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i ∈ proper Q, ∀ u ≤ X, ‖line (Icc 1 u) b i‖ ≤ B) :
    average Q X s a b ≤ (Q:ℝ)^2 * (mass s a * B) := by
  have hm : 0 ≤ mass s a := sum_nonneg fun _ _ => norm_nonneg _
  have hw := (sum_le_sum_of_subset_of_nonneg (subset Q)
    (fun i _ _ => wt_nonneg i)).trans (total_weight Q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (mul_nonneg hm hB))
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (row_bound hs a b i (hb i hi))
    (wt_nonneg i)

theorem pv_mono {q Q : ℕ} (hq : 0 < q) (hu : q ≤ Q) : pv q ≤ pv Q := by
  have h : (q:ℝ) ≤ Q := by exact_mod_cast hu
  unfold pv
  exact mul_le_mul (add_le_add le_rfl (Real.log_le_log (by positivity) h))
    (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (add_nonneg (by norm_num) (Real.log_natCast_nonneg _))

theorem constant_weight (Q X : ℕ) {s : Finset ℕ} (hs : ∀ m ∈ s, 0 < m) (a : ℕ → ℂ) :
    average Q X s a (fun _ => 1) ≤ (Q:ℝ)^2 * (mass s a * pv Q) := by
  refine flat hs _ _ (pv_nonneg Q) ?_
  intro i hi u _
  have hh := mem_sigma.mp hi
  have hc := mem_Icc.mp hh.1
  simp only [line,one_mul]
  exact (prefix_bound hc.1 (mem_filter.mp hh.2).2 u).trans (pv_mono (by omega) hc.2)

theorem log_weight (Q X : ℕ) {s : Finset ℕ} (hs : ∀ m ∈ s, 0 < m) (a : ℕ → ℂ) :
    average Q X s a (fun n => Real.log n) ≤
      (Q:ℝ)^2 * (mass s a * (2 * Real.log X * pv Q)) := by
  have hl := Real.log_natCast_nonneg X
  have hv := pv_nonneg Q
  refine flat hs _ _ (by positivity) ?_
  intro i hi u hu
  have hh := mem_sigma.mp hi
  have hc := mem_Icc.mp hh.1
  refine (log_bound hc.1 (mem_filter.mp hh.2).2 u).trans ?_
  have he : Real.log u ≤ Real.log X := by
    by_cases h : u = 0
    · simpa only [h,Nat.cast_zero,Real.log_zero] using hl
    exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
  exact mul_le_mul (by linarith) (pv_mono (by omega) hc.2) (pv_nonneg _) (by positivity)

end

#print axioms primitive_count
#print axioms total_weight
#print axioms subset
#print axioms raw_bound
#print axioms separate
#print axioms restrict_row
#print axioms row_bound
#print axioms flat
#print axioms pv_mono
#print axioms constant_weight
#print axioms log_weight
end GoldbachZfcReduction.VaughanTypeI
