import MertensBootstrap

/- Compare the weighted sum at u with an integer convolution at u(u+1).
   The short part has at most u rounding error. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensFloor
noncomputable section
open Finset LogMoment MertensIdentity MertensRectangle MertensBounds CoprimeKernel

theorem constant (v : ℕ) : partialSum (fun _ => 1) v = (v:ℝ) := by
  simp [partialSum,Nat.card_Icc]

theorem rounding (X : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |X*(mu d/(d:ℝ)) - mu d * (↑(X/d:ℕ):ℝ)| ≤ 1 := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : (↑(X/d:ℕ):ℝ) ≤ (X:ℝ)/d := by
    rw [div_eq_mul_inv]; exact quotient_le X d
  have h2 : (X:ℝ)/d ≤ (↑(X/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (X/d))).le
  rw [← mul_div_assoc,mul_comm (X:ℝ),mul_div_assoc,← mul_sub,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr h1)]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr h1) (unit d)).trans (by linarith)

theorem short (u X : ℕ) :
    |X*ordinary u - row (fun _ => 1) X u| ≤ (u:ℝ) := by
  unfold ordinary row
  simp_rw [constant]
  rw [mul_sum,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun d (h : d ∈ Icc 1 u) => rounding X (mem_Icc.mp h).1))
  simp [Nat.card_Icc]

theorem bridge {u X : ℕ} {θ : ℝ} (hu : 1 ≤ u) (hx : X = u*(u+1))
    (ht : 0 ≤ θ) (hs : Window u X θ) :
    |ordinary u| ≤ 1/(u:ℝ) + 2*θ*(1+Real.log u) := by
  have hp : 1 ≤ X := by rw [hx]; exact Nat.mul_pos hu (Nat.succ_pos _)
  have hr : row (fun _ => 1) X X = 1 := by
    simp only [row,constant]
    exact floor_sum hp
  have hd : u = X/(u+1) := by rw [hx,Nat.mul_div_cancel _ (Nat.succ_pos _)]
  rw [split_sum hd] at hr
  have hc := columns (g:=fun _ => 1) hd ht (by norm_num : (0:ℝ) ≤ 1) hs
    (fun _ _ => by simp)
  have h0 : (0:ℝ) < X := by exact_mod_cast hp
  have h1 : (0:ℝ) < u := by exact_mod_cast hu
  have he : (X:ℝ)*(1/(u:ℝ)) = u+1 := by
    rw [hx,Nat.cast_mul,Nat.cast_succ]
    field_simp
  have hk : |(X:ℝ)*ordinary u| ≤ (u:ℝ)+1+2*θ*X*(1+Real.log u) := by
    obtain ⟨l,u'⟩ := abs_le.mp (short u X)
    obtain ⟨l',v⟩ := abs_le.mp hc
    apply abs_le.mpr
    constructor <;> linarith only [l,u',l',v,hr]
  rw [abs_mul,abs_of_pos h0] at hk
  apply le_of_mul_le_mul_left _ h0
  rw [mul_add,he]
  linarith only [hk]

end

#print axioms constant
#print axioms rounding
#print axioms short
#print axioms bridge
end GoldbachZfcReduction.MertensFloor
