import VaughanProduct

set_option autoImplicit false
namespace GoldbachZfcReduction.VaughanTail
noncomputable section
open Finset Real VaughanBands VaughanSieve VaughanTypeI VaughanProduct
open VaughanBilinear VaughanIdentity VaughanReduction
open scoped Classical

theorem cost_log {X M N : ℕ} (hl : 1 ≤ log X) (hm : 0 < M) (hn : 0 < N)
    (hu : M ≤ X) (hv : N ≤ X) : 4 + 2*log ((M:ℝ)*N) ≤ 8*log X := by
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith [log_le (mem_Icc.mpr ⟨hm,hu⟩),log_le (mem_Icc.mpr ⟨hn,hv⟩)]

theorem one_band {X Q D j : ℕ} {A : ℝ} (hl : 1 ≤ log X) (hq : 0 < Q)
    (ha : 0 < A) (hb : A ≤ Q) (hu : (Q:ℝ)*A ≤ √X) (hd : A^2 ≤ D)
    (hj : j ∈ bands X D) :
    (∑ i ∈ proper Q, wt i * piece X D j i) ≤ 32*K*(X/A)*Q*(log X)^4 := by
  obtain ⟨hm,hn,hmx,hnx,hp,hw,hh⟩ := dimensions hj
  have hs : ∀ m ∈ strip X D j, 0 < m ∧ m ≤ width X j :=
    fun m h => ⟨(range_of_row h).1,(range_of_row h).2.2⟩
  have ht : ∀ n ∈ Icc 1 (height X j), 0 < n ∧ n ≤ height X j := fun _ h => mem_Icc.mp h
  have he := all_cutoffs hq hm hn X hs ht (c (longMu D)) (c (longLambda D))
  have hi : strip X D j ⊆ Icc 1 (width X j) := fun m h => mem_Icc.mpr (hs m h)
  have hg := product_bound hi hl hmx hnx ha hb hu hd hw hh hp
  have hr := cost_log hl hm hn hmx hnx
  have hn' : 0 ≤ log X := by linarith
  refine le_trans ?_ (he.trans ((mul_le_mul hr hg (sqrt_nonneg _) (by positivity)).trans
    (by apply le_of_eq; ring)))
  apply sum_le_sum_of_subset_of_nonneg (VaughanTypeI.subset Q)
  intro i _ _
  apply mul_nonneg (wt_nonneg _)
  have h : 0 ∈ range (X+1) := by simp
  exact (norm_nonneg _).trans (le_sup' (fun u => ‖block (strip X D j) (Icc 1 (height X j))
    (c (longMu D)) (c (longLambda D)) i u‖) h)

theorem full {X Q D : ℕ} {A : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ log X) (hq : 0 < Q)
    (ha : 0 < A) (hb : A ≤ Q) (hu : (Q:ℝ)*A ≤ √X) (hd : A^2 ≤ D) :
    tail Q X D D ≤ 96*K*(X/A)*Q*(log X)^5 := by
  have hh := sum_le_sum (s:=proper Q) fun i _ =>
    mul_le_mul_of_nonneg_left (bound X D i) (wt_nonneg i)
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  refine hh.trans ((sum_le_card_nsmul _ _ _ fun j hj => one_band hl hq ha hb hu hd hj).trans ?_)
  rw [nsmul_eq_mul]
  have hk := kpos
  refine (mul_le_mul_of_nonneg_right (count hx hl D) (by positivity)).trans ?_
  apply le_of_eq
  ring

end

#print axioms cost_log
#print axioms one_band
#print axioms full
end GoldbachZfcReduction.VaughanTail
