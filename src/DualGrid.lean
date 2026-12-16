import DualBand

set_option autoImplicit false
namespace GoldbachZfcReduction.DualGrid
noncomputable section
open Filter Finset Real UniformTransfer SquareScales QuarterRange DualPairs
open CollarPower DualTranslate DualBand RoughTail PowerWindow
open scoped Classical

variable {ε : ℝ} {T L X : ℕ}

theorem pair (z : Pair) (hz : z ∈ domain T) (X : ℕ) (ε : ℝ) :
    kernel T ε z X =
    if z ∈ rows X (cut X ε) then
      (if Even X then highPart (X-z.1*z.2) (start T) * log z.2 else 0) else 0 := by
  obtain ⟨_,hp,hm,hpo,hmo,_⟩ := mem_filter.mp hz
  have hh : z ∈ rows X (cut X ε) ↔ band ε z.1 z.2 X ∧ (¬ z.1 ∣ X ∧ ¬ z.2 ∣ X) := by
    rw [mem_rows,band]
    tauto
  simp only [kernel,hh]
  by_cases hb : band ε z.1 z.2 X
  · have he : Odd (X-z.1*z.2) ↔ Even X := by
      have hodd := hpo.mul hmo
      have ht := hb.2.2
      rw [Nat.odd_iff] at hodd
      rw [Nat.odd_iff,Nat.even_iff]
      omega
    by_cases hc : ¬ z.1 ∣ X ∧ ¬ z.2 ∣ X
    · rw [if_pos hb,if_pos ⟨hb,hc⟩,entry,if_pos hc,DualSwitch.signed]
      by_cases hx : Even X <;> simp [he,hx]
    · simp [hb,entry,hc]
  · simp [hb]

theorem grid (hg : Good X (cut X ε)) (hy : ⌊root X (1/3)⌋₊ ≤ cut X ε) (hx : X ≤ T)
    (ht : T ≤ 2*X) :
    lifted T X ε = ∑ z ∈ domain T, kernel T ε z X := by
  have hs := cover hg hy hx ht
  have hh : (domain T).filter (fun z => z ∈ rows X (cut X ε)) = rows X (cut X ε) := by
    ext z
    exact mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩
  rw [sum_congr rfl (fun z hz => pair z hz X ε),← sum_filter,hh,lifted]
  split
  · rename_i he
    simp only [if_pos he,rows,sum_sigma,RoughPrimeSum.pure,RoughThin.primes]
  · rename_i he
    simp [he]

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℕ in atTop, ∀ ε : ℝ, ε ≤ 1/6 →
      ∀ L : ℕ, (∑ z ∈ domain T, |∑ X ∈ Ioc L T, kernel T ε z X|) ≤ K*T*scale T A := by
  obtain ⟨K,hk,hK⟩ := DualBand.uniform (A:=A+1) (by linarith)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hK,absorb A] with T h ht
  intro ε he L
  have hl : 0 < log T := by linarith [ht.2.1]
  have hh : ((domain T).card:ℝ) ≤ 2*T*log T := by
    apply (box_count T).trans
    linarith only [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) T) ht.2.1]
  apply (sum_le_sum (fun z hz => h ε he L z hz)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hh (by unfold scale; positivity : 0 ≤ K*scale T (A+1))).trans
  rw [scale,scale,rpow_add_one hl.ne']
  exact le_of_eq (by field_simp; ring)

end

#print axioms pair
#print axioms grid
#print axioms uniform
end GoldbachZfcReduction.DualGrid
