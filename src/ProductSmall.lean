import ProductRows

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductSmall
noncomputable section
open Finset Filter Real Paper7PrimeRows PowerLengths PowerWindow ProductRows
open UniformTransfer BVCharacter PowerDensities CollarPower
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

variable {X Y p r : ℕ}

theorem interval (hp : p ∈ active X Y) (χ : DirichletCharacter ℂ r) :
    ‖(∑ m ∈ slice X Y p, χ m * (log m:ℂ)) -
        (if χ = 1 then ((stop X p:ℂ)-Y) else 0)‖ ≤
      8*(Nat.sqrt (stop X p):ℝ) + log X + (‖err χ (stop X p)‖ + ‖err χ Y‖) := by
  have hx := (extent hp).1.trans_le (extent hp).2.1
  have he : twist χ Y + (∑ m ∈ Ioc Y (stop X p), χ m * (vonMangoldt m:ℂ)) =
      twist χ (stop X p) := by
    have hh (t : ℕ) : Icc 1 t = Ioc 0 t := by ext; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
    rw [twist,twist,hh,hh,sum_Ioc_consecutive _ (Nat.zero_le _) (bounds hp).2.2.1.le]
  have hv : (∑ m ∈ Ioc Y (stop X p), χ m * (vonMangoldt m:ℂ)) -
      (if χ = 1 then ((stop X p:ℂ)-Y) else 0) = err χ (stop X p) - err χ Y := by
    rw [err,err,← he]
    split <;> ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ m ∈ Ioc Y (stop X p), χ m * (vonMangoldt m:ℂ)) _).trans ?_
  rw [hv]
  refine add_le_add ?_ (norm_sub_le _ _)
  rw [ProductRows.slice,sum_filter,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (removed_mass hx Y _)
  refine sum_le_sum fun m _ => ?_
  split
  · rename_i hm
    rw [vonMangoldt_apply_prime hm.1,sub_self,norm_zero]
    exact removed_pos _ _
  · rename_i hm
    rw [zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans (RoughThin.strip hx hm)

theorem rows_bound (hr : 0 < r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (X Y : ℕ) :
    ‖drift X Y χ‖ ≤ ∑ p ∈ active X Y, (8*(Nat.sqrt (stop X p):ℝ) + log X +
      (‖err χ (stop X p)‖ + ‖err χ Y‖)) := by
  have he : (if χ = 1 then (RoughLength.length X Y:ℂ) else 0) =
      ∑ p ∈ active X Y, χ p * (if χ = 1 then ((stop X p:ℂ)-Y) else 0) := by
    by_cases h : χ = 1
    · have hv := (χ.eq_one_iff_conductor_eq_one hr.ne').mp h
      have hu : r = 1 := (show χ.conductor = r from hχ).symm.trans hv
      subst r
      have ht (a : ZMod 1) : χ a = 1 := by rw [χ.level_one,MulChar.one_apply (isUnit_of_subsingleton _)]
      simp only [if_pos h,RoughLength.length,Complex.ofReal_sum,Complex.ofReal_sub,
        Complex.ofReal_natCast,ht,one_mul]
    simp [h]
  rw [drift,ProductRows.factor,he,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (interval hp χ)

theorem uniform {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ (log X)^c → Squarefree r ∧ _root_.Odd r →
      ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
        ‖drift X (cut X ε) χ‖ ≤ H * scale X b := by
  obtain ⟨C,hc',hC⟩ := RoughPrimitive.small_sw hb (by positivity : 0 < 2*c)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hC.and (absorb b))
  refine ⟨56*((1+2*C)*4^b),by positivity,?_⟩
  filter_upwards [window,PowerReciprocal.bounded,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 16 (T:ℝ)))] with X hw hv hl
  intro ε h0 h1 r hr hu hs χ hχ
  let Y := cut X ε
  have hg : Good X Y := (hw ε h0 h1).1
  have hl' : max 16 (T:ℝ) ≤ log X := hl
  have hy : T ≤ Y := by exact_mod_cast (le_max_right _ _).trans (hl'.trans hg.above)
  have hx : 0 < log X := by linarith [hg.big]
  have estimate (n : ℕ) (hn : Y ≤ n) :
      ‖err χ n‖ ≤ C*(4:ℝ)^b*n/(log X)^b := by
    have hn' := hg.wide.trans (log_le_log (by exact_mod_cast (show 0 < Y by linarith [hg.low]))
      (by exact_mod_cast hn : (Y:ℝ) ≤ n))
    have h4 : 16 ≤ log X := (le_max_left _ _).trans hl'
    have hu' : (r:ℝ) ≤ (log n)^(2*c) := by
      rw [rpow_mul (log_natCast_nonneg n),rpow_two]
      exact hu.trans (rpow_le_rpow hx.le (by nlinarith) hc.le)
    exact ((hT n (hy.trans hn)).1 r hr hu' hs χ hχ).trans
      ((mul_le_mul_of_nonneg_left (RoughRow.transfer hb hg hn) hc').trans (le_of_eq (by ring)))
  apply (rows_bound hr χ hχ X Y).trans
  have hh := mul_le_mul_of_nonneg_left (RoughLength.total (hv ε h0 h1))
    (by positivity : 0 ≤ (1+2*C)*4^b/(log X)^b)
  apply le_trans _ (hh.trans (le_of_eq (by unfold scale; ring)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hn := (bounds hp).2.2.1.le
  have hh' := (hT (stop X p) (hy.trans hn)).2
  have hs' : (1:ℝ) ≤ Nat.sqrt (stop X p) := by
    exact_mod_cast Nat.le_sqrt.mpr (by have := hg.low; omega)
  have hw' := hg.wide.trans (log_le_log (by exact_mod_cast (show 0 < Y by linarith [hg.low]))
    (by exact_mod_cast hn : (Y:ℝ) ≤ stop X p))
  have hm : 8*(Nat.sqrt (stop X p):ℝ)+log X ≤ minorCost (stop X p) := by
    rw [minorCost]
    have h2 : 1 ≤ log (stop X p) := hh'.2.1
    nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg (log (stop X p))),
      mul_le_mul_of_nonneg_left (one_le_pow₀ h2 (n:=2)) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt (stop X p)))]
  have hm' := (hm.trans hh'.2.2).trans (RoughRow.transfer hb hg hn)
  have hv' := (estimate Y le_rfl).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (Y:ℝ) ≤ stop X p by exact_mod_cast hn)
    (by positivity)) (by positivity))
  exact (add_le_add hm' (add_le_add (estimate _ hn) hv')).trans (le_of_eq (by ring))

end

#print axioms interval
#print axioms rows_bound
#print axioms uniform
end GoldbachZfcReduction.ProductSmall
