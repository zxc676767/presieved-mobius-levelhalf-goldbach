import Paper7PrimeRows

set_option autoImplicit false
namespace GoldbachZfcReduction.CollarReciprocal
noncomputable section
open Filter Finset ChebyshevBudget Paper7PrimeRows WeightedPan SquareScales Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

theorem crude (n : ℕ) : psiSum n ≤ 4*(n:ℝ) := by
  apply (chebyshev n).trans
  exact mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (Nat.cast_nonneg _)

theorem increment {n : ℕ} (hn : 1 ≤ n) :
    psiSum n / n - psiSum n / ((n:ℝ)+1) ≤ 4*(log ((n:ℝ)+1)-log n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hm := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
  rw [log_div hp.ne' (by positivity)] at hm
  have hh : psiSum n / n - psiSum n / ((n:ℝ)+1) ≤ 4*(1-(n:ℝ)/(n+1)) := by
    rw [show psiSum n / n - psiSum n / ((n:ℝ)+1) = (psiSum n / n)/((n:ℝ)+1) by field_simp; ring,
      show 4*(1-(n:ℝ)/(n+1)) = 4/((n:ℝ)+1) by field_simp]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (crude n)) (by positivity)
  linarith

theorem summation {Y n : ℕ} (hy : 1 ≤ Y) (hn : Y ≤ n) :
    ∑ d ∈ Ioc Y n, vonMangoldt d / (d:ℝ) ≤ 4*(log n-log Y)+psiSum n / n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Ioc_self,sum_empty,sub_self,mul_zero,zero_add]
    exact div_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg) (Nat.cast_nonneg _)
  | succ n hn ih =>
    have ha : Ioc Y (n+1) = insert (n+1) (Ioc Y n) := by ext; simp; omega
    have hb : psiSum (n+1) = psiSum n + vonMangoldt (n+1) := sum_Icc_succ_top (by omega : 1 ≤ n+1) _
    rw [ha,sum_insert (by simp),hb,Nat.cast_add,Nat.cast_one,add_div]
    linarith [increment (hy.trans hn)]

theorem estimate {s : Finset ℕ} {Y n : ℕ} (hy : 1 ≤ Y) (hn : Y ≤ n)
    (hs : s ⊆ Ioc Y n) (hp : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, log p / (p:ℝ) ≤ 4*(1+log n-log Y) := by
  have he : (∑ p ∈ s, log p / (p:ℝ)) = ∑ p ∈ s, vonMangoldt p / (p:ℝ) :=
    sum_congr rfl fun p h => by rw [vonMangoldt_apply_prime (hp p h)]
  rw [he]
  apply (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))).trans
  have hv : (0:ℝ) < n := by exact_mod_cast (hy.trans hn)
  have ht := (div_le_iff₀ hv).mpr (crude n)
  linarith [summation hy hn]

theorem range_bound {X Y E : ℕ} (hy : 1 ≤ Y) (he : dual X Y ≤ E)
    (hn : Y ≤ E) (hl : ∀ p ∈ active X Y, log X / 3 ≤ log p) :
    (∑ p ∈ active X Y, ((p:ℝ)-1)⁻¹)*log X ≤ 24*(1+log E-log Y) := by
  have hs : active X Y ⊆ Ioc Y E := fun p h =>
    let t := mem_Ioc.mp (mem_filter.mp h).1
    mem_Ioc.mpr ⟨t.1,t.2.trans he⟩
  have h0 := estimate hy hn hs (fun _ h => (mem_filter.mp h).2.1)
  rw [sum_mul]
  apply le_trans _ (show 6*(∑ p ∈ active X Y, log p / (p:ℝ)) ≤ _ by linarith)
  rw [mul_sum]
  refine sum_le_sum fun p h => ?_
  have ht : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp h).2.1.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ) := by linarith
  rw [inv_mul_eq_div,← mul_div_assoc,div_le_div_iff₀ h1 h2]
  nlinarith [mul_le_mul_of_nonneg_right (hl p h) h2.le,
    mul_nonneg (sub_nonneg.mpr ht) (log_natCast_nonneg p)]

theorem collar {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌊cap X A⌋₊
      (∑ p ∈ active X Y, ((p:ℝ)-1)⁻¹) ≤ 96*(4*A+30)*log (log X)/log X := by
  filter_upwards [Paper7Dual.location ha, Paper7Dual.order ha, QuarterRange.range ha,
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (1:ℝ))] with X hc he hx hv
  let Y := ⌊cap X A⌋₊
  let E := max Y (dual X Y)
  have hl : 0 < log X := by linarith [hx.2.1]
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by linarith [hx.1])
  have hy : 1 ≤ Y := Nat.le_floor (by rw [Nat.cast_one]; linarith [hc.1])
  have hY : (0:ℝ) < Y := by exact_mod_cast hy
  have hE : (E:ℝ) ≤ Paper7Dual.size X A := by
    rw [show E = max Y (dual X Y) by rfl,Nat.cast_max]
    exact max_le ((Nat.floor_le (by linarith [hc.1] : 0 ≤ cap X A)).trans hc.2.1) he.2
  have h0 : 0 < (E:ℝ) := by exact_mod_cast hy.trans (le_max_left Y (dual X Y))
  have h1 : ∀ p ∈ active X Y, log X / 3 ≤ log p := by
    intro p h
    have hk : cap X A < (p:ℝ) := Nat.floor_lt (by linarith [hc.1]) |>.mp (mem_Ioc.mp (mem_filter.mp h).1).1
    have hu := log_le_log (rpow_pos_of_pos hp (1/3:ℝ)) (hx.2.2.2.2.1.trans hk.le)
    rw [log_rpow hp] at hu
    linarith
  have ht := range_bound hy (le_max_right Y (dual X Y)) (le_max_left Y (dual X Y)) h1
  have hu := log_le_log h0 hE
  rw [Paper7Dual.size,log_mul (by positivity) (by positivity),log_rpow hl] at hu
  have hs : sqrt X / (log X)^(4*A+30) ≤ 2*(Y:ℝ) := by
    apply (le_max_right (2:ℝ) _).trans
    change cap X A ≤ _
    have ht' : cap X A < (Y:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [show (1:ℝ) ≤ Y by exact_mod_cast hy]
  have h2 := log_le_log (by positivity) hs
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) hY.ne',log_rpow hl] at h2
  have h3 : 1 ≤ log (log X) := hv
  have h4 : 1 ≤ (4*A+30)*log (log X) := one_le_mul_of_one_le_of_one_le (by linarith) h3
  apply (le_div_iff₀ hl).mpr
  change (∑ p ∈ active X Y, ((p:ℝ)-1)⁻¹)*log X ≤ _
  change _ ≤ 24*(1+log E-log Y) at ht
  linarith only [ht,hu,h2,h4,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end

#print axioms crude
#print axioms increment
#print axioms summation
#print axioms estimate
#print axioms range_bound
#print axioms collar
end GoldbachZfcReduction.CollarReciprocal
