import LineEnergy

set_option autoImplicit false
namespace GoldbachZfcReduction.PairLayer
noncomputable section
open Finset Real Filter LineEnergy
open scoped Classical

def jump (t : ℕ) := log (↑(t+1:ℕ)) - log t

theorem pos (t : ℕ) : 0 ≤ jump t := by
  cases t with
  | zero => simp [jump]
  | succ n =>
    exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _)))

theorem telescope (X : ℕ) : ∑ t ∈ range X, jump t = log X := by
  induction X with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,jump]; ring

theorem layer {x X : ℕ} (h : x ≤ X) :
    ∑ t ∈ range X, (if t < x then jump t else 0) = log x := by
  rw [← sum_filter,← telescope x]
  have he : (range X).filter (fun t => t < x) = range x := by
    ext t
    rw [mem_filter,mem_range,mem_range]
    omega
  rw [he]

variable {ι : Type} {s : Finset ι} {X : ℕ} {C : ℝ}

theorem one (a : ι → ℝ) (d : ι → ℕ) (hd : ∀ i ∈ s, d i ≤ X)
    (h : ∀ t < X, ∑ i ∈ s, (if t < d i then a i else 0) ≤ C) :
    ∑ i ∈ s, a i * log (d i) ≤ C*log X := by
  have he : ∑ i ∈ s, a i * log (d i) =
      ∑ t ∈ range X, (∑ i ∈ s, if t < d i then a i else 0) * jump t := by
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← layer (hd i hi),mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split <;> simp
  rw [he,← telescope X,mul_sum]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (h t (mem_range.mp ht)) (pos t)

theorem two (a : ι → ℝ) (d e : ι → ℕ) (hd : ∀ i ∈ s, d i ≤ X) (he : ∀ i ∈ s, e i ≤ X)
    (h : ∀ t < X, ∀ u < X, ∑ i ∈ s, (if t < d i ∧ u < e i then a i else 0) ≤ C) :
    ∑ i ∈ s, a i * log (d i) * log (e i) ≤ C*log X*log X := by
  apply one (fun i => a i * log (d i)) e he
  intro u hu
  have ht := one (C:=C) (fun i => if u < e i then a i else 0) d hd (fun t ht => by
    simpa only [ite_and] using h t ht u hu)
  simpa only [ite_mul,zero_mul] using ht

theorem four (a : ι → ℝ) (d e m n : ι → ℕ)
    (hd : ∀ i ∈ s, d i ≤ X) (he : ∀ i ∈ s, e i ≤ X)
    (hm : ∀ i ∈ s, m i ≤ X) (hn : ∀ i ∈ s, n i ≤ X)
    (h : ∀ t < X, ∀ u < X, ∀ v < X, ∀ w < X, ∑ i ∈ s,
      (if t < d i ∧ u < e i ∧ v < m i ∧ w < n i then a i else 0) ≤ C) :
    ∑ i ∈ s, a i * log (d i) * log (e i) * log (m i) * log (n i) ≤ C*(log X)^4 := by
  rw [show C*(log X)^4 = C*log X*log X*log X*log X by ring]
  apply two (fun i => a i * log (d i) * log (e i)) m n hm hn
  intro v hv w hw
  have ht := two (C:=C) (fun i => if v < m i ∧ w < n i then a i else 0) d e hd he
    (fun t ht u hu => by simpa only [ite_and] using h t ht u hu v hv w hw)
  simpa only [ite_mul,zero_mul] using ht

theorem integer (a : ι → ℤ) (d e m n : ι → ℕ)
    (hd : ∀ i ∈ s, d i ≤ X) (he : ∀ i ∈ s, e i ≤ X)
    (hm : ∀ i ∈ s, m i ≤ X) (hn : ∀ i ∈ s, n i ≤ X)
    (h : ∀ t < X, ∀ u < X, ∀ v < X, ∀ w < X, (↑(∑ i ∈ s,
      if t < d i ∧ u < e i ∧ v < m i ∧ w < n i then a i else 0):ℝ) ≤ C) :
    ∑ i ∈ s, (a i:ℝ) * log (d i) * log (e i) * log (m i) * log (n i) ≤ C*(log X)^4 := by
  apply four (fun i => (a i:ℝ)) d e m n hd he hm hn
  intro t ht u hu v hv w hw
  simpa only [Int.cast_sum,apply_ite (Int.cast : ℤ → ℝ),Int.cast_zero] using h t ht u hu v hv w hw

end

#print axioms pos
#print axioms telescope
#print axioms layer
#print axioms one
#print axioms two
#print axioms four
#print axioms integer
end GoldbachZfcReduction.PairLayer
