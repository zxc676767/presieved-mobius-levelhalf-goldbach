import MertensWindows

/- Each step gains a half power of the logarithm, starting at the trivial bound. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.MertensBootstrap
noncomputable section
open Filter Finset PrefixPNT UniformTransfer MertensIdentity MertensScale MertensWindows

theorem zero : Saving S 0 := by
  refine ⟨1,by norm_num,Eventually.of_forall fun n => ?_⟩
  unfold S LogMoment.partialSum
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun i (_ : i ∈ Icc 1 n) => unit i))
  simp [scale,Nat.card_Icc]

theorem balance {X : ℕ} (hl : 0 < Real.log X) (a C : ℝ) :
    11*(C*(2:ℝ)^a/(Real.log X)^a)*X*(t X)^2 =
    11*C*(2:ℝ)^a*scale X (a+1/2)*Real.log X := by
  have he : ((Real.log X)^(1/2:ℝ))^2 = Real.log X := by
    rw [← Real.sqrt_eq_rpow,Real.sq_sqrt hl.le]
  have hh := Real.rpow_pos_of_pos hl a
  have hk := Real.rpow_pos_of_pos hl (1/2:ℝ)
  rw [square hl,scale,Real.rpow_add hl]
  field_simp
  linear_combination 11*C*(2:ℝ)^a*X*(Real.log X)^a * he

theorem step (hp : PNT) {a : ℝ} (ha : 0 ≤ a) (h : Saving S a) :
    Saving S (a+1/2) := by
  obtain ⟨C,hc,hS⟩ := h
  have hb : 0 < a+1/2 := by linarith
  obtain ⟨B,hB,hP⟩ := hp (4*(a+1/2)) (by positivity)
  refine ⟨2+2*B+11*C*(2:ℝ)^a,by positivity,?_⟩
  filter_upwards [ready 1,cutoff hb.le,previous ha hc hS,prime_error hb.le hB hP]
    with X hv hu hs he
  obtain ⟨hl,ht,hz,_,_⟩ := hv
  have h0 : 0 < Real.log X := by linarith
  obtain ⟨hd,hg,_⟩ := gap h0 ht
  have hh := Real.log_le_log (by exact_mod_cast hz : (0:ℝ) < Z X)
    (show (Z X:ℝ) ≤ Real.exp (t X) from Nat.floor_le (Real.exp_pos _).le)
  rw [Real.log_exp] at hh
  have h1 := MertensStep.simplified (X:=X) (D:=D X) (Z:=Z X)
    (θ:=C*(2:ℝ)^a/(Real.log X)^a) (ξ:=B/(Real.log X)^(a+1/2))
    rfl hd hz (by positivity) (by positivity) hs he hl (by linarith) hh hg
  rw [balance h0] at h1
  have h2 := mul_le_mul_of_nonneg_right hu h0.le
  apply le_of_mul_le_mul_right _ h0
  unfold scale at *
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

theorem half_steps (hp : PNT) (j : ℕ) : Saving S ((j:ℝ)/2) := by
  induction j with
  | zero => simpa using zero
  | succ j ih =>
    rw [Nat.cast_succ,add_div]
    exact step hp (by positivity) ih

theorem all (hp : PNT) (a : ℝ) : Saving S a := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2*a)
  obtain ⟨C,hc,hC⟩ := half_steps hp j
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,absorb a] with n hn ht
  have hl := ht.2.1
  have h0 : 0 < Real.log n := by linarith
  exact hn.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (Real.rpow_pos_of_pos h0 a)
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))) hc)

end

#print axioms zero
#print axioms balance
#print axioms step
#print axioms half_steps
#print axioms all
end GoldbachZfcReduction.MertensBootstrap
