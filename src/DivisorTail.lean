import SquareCoordinates

/- Keep the factor Z+1 in the denominator even if Z is zero. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.DivisorTail
noncomputable section
open Finset

def tau (a : ℕ) : ℝ := a.divisors.card

theorem harmonic (X : ℕ) : (∑ j ∈ Icc 1 X, (j:ℝ)⁻¹) ≤ 1+Real.log X := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log X

theorem step {j : ℕ} (hj : 1 ≤ j) :
    1/(j:ℝ)^2 ≤ 2*((j:ℝ)⁻¹-((j:ℝ)+1)⁻¹) := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by linarith
  calc
    _ ≤ 2/((j:ℝ)*(j+1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ = _ := by field_simp

theorem telescoping {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    (∑ j ∈ Ico m n, 1/(j:ℝ)^2) ≤ 2/(m:ℝ) := by
  calc
    _ ≤ ∑ j ∈ Ico m n, 2*((j:ℝ)⁻¹-((j:ℝ)+1)⁻¹) :=
      sum_le_sum fun _ hj => step (hm.trans (mem_Ico.mp hj).1)
    _ = 2*((m:ℝ)⁻¹-(n:ℝ)⁻¹) := by
      rw [← mul_sum,sum_Ico_eq_sub _ hn]
      have he : ∀ k : ℕ, (∑ j ∈ range k, ((j:ℝ)⁻¹-((j:ℝ)+1)⁻¹)) = -(k:ℝ)⁻¹ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
      rw [he,he]
      ring
    _ ≤ _ := by rw [div_eq_mul_inv]; linarith [show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity]

theorem multiples (Z X : ℕ) {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ) :
    (∑ a ∈ (Icc (Z+1) X).filter (fun a => k ∣ a), f a) =
      ∑ j ∈ Ico (Z/k+1) (X/k+1), f (j*k) := by
  symm
  refine sum_bij' (fun j _ => j*k) (fun a _ => a/k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.div_lt_iff_lt_mul hk).mp hl,
      (Nat.le_div_iff_mul_le hk).mp (Nat.lt_succ_iff.mp hu)⟩,dvd_mul_left _ _⟩
  · intro a ha
    obtain ⟨hi,hd⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_Ico.mpr ⟨(Nat.div_lt_iff_lt_mul hk).mpr (by rwa [Nat.div_mul_cancel hd]),
      Nat.lt_succ_of_le (Nat.div_le_div_right hu)⟩
  · exact fun _ _ => Nat.mul_div_cancel _ hk
  · exact fun _ h => Nat.div_mul_cancel (mem_filter.mp h).2

theorem row {Z X k : ℕ} (hz : Z ≤ X) (hk : 0 < k) :
    (∑ a ∈ (Icc (Z+1) X).filter (fun a => k ∣ a), 1/(a:ℝ)^2) ≤
      2/((Z:ℝ)+1)*(k:ℝ)⁻¹ := by
  rw [multiples Z X hk]
  have ht : Z+1 ≤ (Z/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hm : (Z:ℝ)+1 ≤ ((Z/k:ℕ):ℝ)*k + k := by
    rw [← add_one_mul]
    exact_mod_cast ht
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  calc
    _ = (∑ j ∈ Ico (Z/k+1) (X/k+1), 1/(j:ℝ)^2) / (k:ℝ)^2 := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul,mul_pow,div_div]
    _ ≤ 2/((Z/k+1:ℕ):ℝ)/(k:ℝ)^2 := div_le_div_of_nonneg_right
      (telescoping (m:=Z/k+1) (n:=X/k+1) (Nat.succ_pos _) (Nat.succ_le_succ (Nat.div_le_div_right hz))) (sq_nonneg _)
    _ = 2/((((Z/k:ℕ):ℝ)*k+k))*(k:ℝ)⁻¹ := by
      rw [Nat.cast_add,Nat.cast_one,← add_one_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm) (by positivity)

theorem exchange (Z X : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Icc (Z+1) X, tau a * f a) =
      ∑ k ∈ Icc 1 X, ∑ a ∈ (Icc (Z+1) X).filter (fun a => k ∣ a), f a := by
  simp_rw [sum_filter]
  rw [sum_comm (s:=Icc 1 X)]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  have he : (Icc 1 X).filter (fun k => k ∣ a) = a.divisors := by
    ext k
    rw [mem_filter,Nat.mem_divisors,mem_Icc]
    have hp : 0 < a := by omega
    exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,
      (Nat.le_of_dvd hp h.1).trans hu⟩,h.1⟩⟩
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,tau]

theorem divisor_tail {Z X : ℕ} (hz : Z ≤ X) :
    (∑ a ∈ Icc (Z+1) X, tau a * (1/(a:ℝ)^2)) ≤
      2/((Z:ℝ)+1)*(1+Real.log X) := by
  rw [exchange]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic X) (by positivity : 0 ≤ 2/((Z:ℝ)+1)))
  rw [mul_sum]
  exact sum_le_sum fun _ hk => row hz (mem_Icc.mp hk).1

theorem tau_sum (X : ℕ) :
    (∑ a ∈ Icc 1 X, tau a) ≤ (X:ℝ)*(1+Real.log X) := by
  have he := exchange 0 X (fun _ => 1)
  simp only [zero_add,mul_one,sum_const,nsmul_eq_mul] at he
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic X) (Nat.cast_nonneg (α:=ℝ) X))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hp : 0 < k := (mem_Icc.mp hk).1
  rw [ChebyshevBudget.multiple_count X k hp,← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp : (0:ℝ)<k)]
  exact_mod_cast Nat.div_mul_le_self X k

end

#print axioms tau_sum
#print axioms harmonic
#print axioms step
#print axioms telescoping
#print axioms multiples
#print axioms row
#print axioms exchange
#print axioms divisor_tail
end GoldbachZfcReduction.DivisorTail
