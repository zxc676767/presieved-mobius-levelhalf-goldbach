import ProductLow

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductFlip
noncomputable section
open Finset Real Paper7PrimeRows ProductLow ProductRows WeightedPan RoughTail
open Paper7Cut RoughLevels PowerLengths
open scoped Classical

def support (X Y e p D : ℕ) := (ProductRows.slice X Y p).filter
  (fun m => e ∣ X-p*m ∧ p*m+e*(D+1) ≤ X ∧ Squarefree ((X-p*m)/e))
def column (X Y D e : ℕ) :=
  ∑ p ∈ active X Y, ∑ m ∈ support X Y e p D, weight ((X-p*m)/e) * log m
def flipped (X Y D : ℕ) := ∑ e ∈ Icc 1 (dual X D), column X Y D e

variable {X Y D e p m : ℕ}

theorem cell_eq (he : 0 < e) (hp : p ∈ active X Y) (hm : m ∈ ProductRows.slice X Y p)
    (D : ℕ) :
    (if e ∣ X-p*m ∧ p*m+e*(D+1) ≤ X ∧ Squarefree ((X-p*m)/e)
      then weight ((X-p*m)/e) * log m else 0) = cell (X-p*m) e D * log m := by
  have hx := (PowerLift.extent hp (mem_filter.mp hm).1).1.trans (Nat.sub_le X 2)
  have hh : D < (X-p*m)/e ↔ p*m+e*(D+1) ≤ X := by
    rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le he,mul_comm (D+1)]
    omega
  by_cases hs : Squarefree ((X-p*m)/e)
  · by_cases hd : e ∣ X-p*m
    · simp only [hd,hs,cell,hh,if_true,and_true,true_and,ite_mul,zero_mul]
    simp [hd,cell]
  simp [hs,cell,weight,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem identify (X Y D : ℕ) : flipped X Y D = ProductLow.tail X Y D := by
  rw [flipped,ProductLow.tail,RoughPrimeSum.pure]
  unfold column
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simp only [support,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_congr rfl (fun e he => cell_eq (mem_Icc.mp he).1 hp hm D),← sum_mul]
  have hv := PowerLift.extent hp (mem_filter.mp hm).1
  have hx : 0 < X-p*m := by omega
  rw [swap _ _ _ hx,WeightedPan.row_cut hx (by omega),RoughTail.split hx D,add_sub_cancel_left]

theorem arithmetic (hx : Even X) (he : 0 < e) (hp : p ∈ active X Y)
    (hm : m ∈ support X Y e p D) :
    let d := (X-p*m)/e
    D < d ∧ Squarefree d ∧ p*m+e*d = X ∧
    (e*d).Coprime X ∧ _root_.Odd e ∧ _root_.Odd d ∧
    Nat.Coprime (p*m) (e*d) := by
  obtain ⟨hs,hd,hu,hf⟩ := mem_filter.mp hm
  obtain ⟨hh,hg⟩ := mem_filter.mp hs
  have hn := (PowerLift.extent hp hh).1.trans (Nat.sub_le X 2)
  have hc : Nat.Coprime X (p*m) := Nat.coprime_mul_iff_right.mpr
    ⟨((bounds hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm,
      (hg.1.coprime_iff_not_dvd.mpr hg.2).symm⟩
  have ha := Nat.mul_div_cancel' hd
  have hb : Nat.Coprime (e*((X-p*m)/e)) X := by
    rw [ha]; exact ((Nat.coprime_self_sub_right hn).mpr hc).symm
  have ho := Nat.odd_mul.mp (Nat.coprime_two_right.mp (hb.of_dvd_right (even_iff_two_dvd.mp hx)))
  refine ⟨(Nat.le_div_iff_mul_le he).mpr (by change (D+1)*e ≤ X-p*m; rw [mul_comm]; omega),hf,by omega,hb,ho.1,ho.2,?_⟩
  rw [ha]
  exact (Nat.coprime_sub_self_right hn).mpr hc.symm

theorem upper {A : ℝ} (hx : 0 < X) (hl : 0 < log X) :
    (dual X (limit X A):ℝ) ≤ √X * (log X)^(A+1+8) := by
  have hp := rpow_pos_of_pos hl (A+1+8)
  have hv : √X/(log X)^(A+1+8) < (limit X A:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (dual X (limit X A):ℝ)*((limit X A:ℝ)+1) ≤ X := by
    exact_mod_cast PowerWindow.product_le X (limit X A)
  apply le_of_mul_le_mul_right _ (show 0 < √X/(log X)^(A+1+8) by positivity)
  apply (mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg _)).trans (hu.trans _)
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne',mul_self_sqrt (Nat.cast_nonneg _)]

end

#print axioms cell_eq
#print axioms identify
#print axioms arithmetic
#print axioms upper
end GoldbachZfcReduction.ProductFlip
