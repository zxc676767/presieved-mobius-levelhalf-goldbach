import Paper4Cross

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Budget
noncomputable section
open Finset Real Paper4Cross
variable {Q q N : ℕ} {A F B C : ℝ} {f : ℝ → ℝ}

def radius (N q : ℕ) := 1/(2*q*√(2*(N:ℝ)))

theorem scale {L R : ℝ} (hl : 2 ≤ L) (ha : 6 ≤ A) (hu : (Q:ℝ) ≤ R/L^A)
    (hq : q ≤ Q) : (q:ℝ)*L^6 ≤ R := by
  have hp : 0 < L := by linarith
  have he : L^6 ≤ L^A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast ha)
  exact (mul_le_mul (by exact_mod_cast hq) he (by positivity) (by positivity)).trans
    ((le_div_iff₀ (by positivity)).mp hu)

theorem geometry {L : ℝ} (hn : 16 ≤ N) (hl : 2 ≤ L)
    (hq : 0 < q) (h : (q:ℝ)*L^6 ≤ √(2*(N:ℝ))) :
    q ≤ N ∧ L/N ≤ radius N q ∧ radius N q ≤ 1/2 ∧
      (q:ℝ)*(1+N*radius N q) ≤ 2*√(2*(N:ℝ)) := by
  let R := √(2*(N:ℝ))
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr : 0 < R := by unfold R; positivity
  have hs : R^2 = 2*N := Real.sq_sqrt (by positivity)
  have hn' : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hr' : 1 ≤ R := by nlinarith
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqr : (q:ℝ) ≤ R :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith : 1 ≤ L) (n:=6))).trans h
  have hq0 : 0 < (q:ℝ) := by linarith
  have he : 4*L ≤ L^6 := by
    rw [show L^6=L*L^5 by ring]
    have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 5
    nlinarith
  have hk : (q:ℝ)*(4*L) ≤ R :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans h
  change q ≤ N ∧ L/N ≤ 1/(2*q*R) ∧ 1/(2*q*R) ≤ 1/2 ∧
    (q:ℝ)*(1+N*(1/(2*q*R))) ≤ 2*R
  refine ⟨?_,?_,?_,?_⟩
  · have hle : R ≤ (N:ℝ) := by nlinarith
    exact_mod_cast hqr.trans hle
  · rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk hr.le]
  · exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  · have hval : (q:ℝ)*(N*(1/(2*q*R))) = R/4 := by
      field_simp
      nlinarith
    rw [mul_add,mul_one,hval]
    linarith

theorem main_cost {L X : ℝ} (hl : 1 ≤ L) (hx : 0 < X) (F B : ℝ) :
    (L^5)⁻¹*(2*(L/X)*(2*X*F)^2) +
      2*((B/(128*X^3))^2/(7*(L/X)^7)) ≤ (8*F^2+B^2)*X/L^4 := by
  have hp : 0 < L := by linarith
  have h1 : (L^5)⁻¹*(2*(L/X)*(2*X*F)^2) = 8*F^2*X/L^4 := by field_simp; ring
  have h2 : 2*((B/(128*X^3))^2/(7*(L/X)^7)) = B^2*X/(57344*L^7) := by field_simp; ring
  rw [h1,h2,add_mul,add_div]
  refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  nlinarith [pow_le_pow_right₀ hl (by decide : 4 ≤ (7:ℕ)),pow_nonneg hp.le 7]

theorem remainder_cost {L X R K D : ℝ} (hl : 1 ≤ L) (hx : 0 < X) (hk : 0 ≤ K)
    (h1 : (q:ℝ)*L^6 ≤ R) (h2 : (q:ℝ)*(1+X*D) ≤ 2*R) :
    4*L^5 * (q*(K*(1+X*(L/X))*L^4)) + 4 * (q*(K*(1+X*D)*L^4)) ≤
      16*R*K*L^4 := by
  have hl0 : 0 < L := by linarith
  have hu : (q:ℝ)*L^5*(1+L) ≤ 2*R := by
    refine (mul_le_mul_of_nonneg_left (show 1+L ≤ 2*L by linarith)
      (by positivity : 0 ≤ (q:ℝ)*L^5)).trans ?_
    linarith
  rw [mul_div_cancel₀ _ hx.ne']
  have hm : 0 ≤ K*L^4 := by positivity
  linarith only [mul_le_mul_of_nonneg_right hu hm,mul_le_mul_of_nonneg_right h2 hm]

theorem individual [NeZero q] (hn : 16 ≤ N) (hl : 2 ≤ log N)
    (hq : (q:ℝ)*(log N)^6 ≤ √(2*(N:ℝ))) (hc : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ F) (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hd : ContDiff ℝ 4 f) (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B)
    (hm : mean q N f C (log N/N)) (hm' : mean q N f C (radius N q)) :
    (∫ t in -radius N q..radius N q, cost q N f t) ≤
      (q.totient:ℝ)⁻¹*((8*F^2+B^2)*N/(log N)^4) +
        16*√(2*(N:ℝ))*(C+36*F^2)*(log N)^4 := by
  obtain ⟨hqn,hr,hu,hk⟩ := geometry hn hl (NeZero.pos q) hq
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hl' : 1 ≤ log N := by linarith
  have h0 : 0 < log N := by linarith
  have h1 : 0 < log N/N := by positivity
  have he := combined hn hl' hqn hf hs hd hb h1 hr hu (one_le_pow₀ hl' (n:=5))
  rw [add_assoc] at he
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left
    (main_cost hl' hp F B) (by positivity)) ?_)
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (energy_bound h1.le (hr.trans hu) hm) (by positivity))
    (mul_le_mul_of_nonneg_left (energy_bound (h1.le.trans hr) hu hm') (by positivity))).trans
    (remainder_cost hl' hp (by positivity) hq hk)

theorem summed {L R X U V : ℝ} (hl : 0 < L) (hx : 0 < X) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hr : 0 ≤ R) (he : R^2 = 2*X) (hq : (Q:ℝ)*L^6 ≤ R)
    (ht : (∑ i ∈ range Q, ((i+1).totient:ℝ)⁻¹) ≤ 6*L^2) :
    (∑ i ∈ range Q, (((i+1).totient:ℝ)⁻¹*(U*X/L^4) + 16*R*V*L^4)) ≤
      (6*U+32*V)*X/L^2 := by
  rw [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,add_mul,add_div]
  refine add_le_add ((mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ U*X/L^4)).trans ?_) ?_
  · exact le_of_eq (by field_simp; ring)
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 16*R*V),
      congrArg (fun a => 16*a*V) he]

/-- For the variable arc radii only two instances of the character estimate
    per modulus are needed. No restriction on the sign of the smooth window. -/
theorem aggregate (hn : 16 ≤ N) (hl : 2 ≤ log N) (ha : 6 ≤ A)
    (hq : (Q:ℝ) ≤ √(2*(N:ℝ))/(log N)^A) (hc : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ F) (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hd : ContDiff ℝ 4 f) (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B)
    (hm : ∀ q, 1 ≤ q → q ≤ Q →
      mean q N f C (log N/N) ∧ mean q N f C (radius N q)) :
    (∑ i ∈ range Q, ∫ t in -radius N (i+1)..radius N (i+1), cost (i+1) N f t) ≤
      (6*(8*F^2+B^2)+32*(C+36*F^2))*N/(log N)^2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh : Q ≤ N := by
    by_cases h : Q = 0
    · omega
    · exact (geometry hn hl (Nat.pos_of_ne_zero h) (scale hl ha hq le_rfl)).1
  have ht := BVArithmetic.totient_sum (by linarith : 1 ≤ log N) hh
  rw [← Nat.Ico_succ_right,sum_Ico_eq_sum_range,Nat.succ_sub_one] at ht
  simp only [add_comm 1] at ht
  refine le_trans (sum_le_sum ?_) (summed (by linarith : 0 < log N) hp (by positivity)
    (by positivity) (by positivity) (Real.sq_sqrt (by positivity)) (scale hl ha hq le_rfl) ht)
  intro i hi
  have h : i+1 ≤ Q := mem_range.mp hi
  obtain ⟨hu,hv⟩ := hm (i+1) (by omega) h
  exact individual hn hl (scale hl ha hq h) hc hf hs hd hb hu hv

end

#print axioms scale
#print axioms geometry
#print axioms main_cost
#print axioms remainder_cost
#print axioms individual
#print axioms summed
#print axioms aggregate
end GoldbachZfcReduction.Paper4Budget
