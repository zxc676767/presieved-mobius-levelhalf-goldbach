import RoughTail
import Paper4Divisors

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughThin
noncomputable section
open Filter Finset Real PowerLengths Paper7PrimeRows CollarPower PowerWindow
open Paper7Cut RoughTail PowerDensities SquareScales
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def good (X : ℕ) (m : ℕ) := Nat.Prime m ∧ ¬ m ∣ X

def primes (X Y p D : ℕ) :=
    ∑ m ∈ (Ioc Y (stop X p)).filter (good X), highPart (X-p*m) D * log m

variable {X Y p m : ℕ}

theorem pointwise {B : ℝ} (hb : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*root n (1/8))
    (hb' : 0 ≤ B) {n : ℕ} (hn : 0 < n) (hx : n ≤ X) (D : ℕ) :
    |highPart n D| ≤ B * root X (1/8) * log X := by
  have hu := (hb n hn).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hx : (n:ℝ) ≤ X) (by norm_num)) hb')
  unfold highPart
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _d ∈ n.divisors.filter (fun d => D < d), log X)
  · refine sum_le_sum fun d hd => ?_
    have h := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    exact BadModulus.weight_bound (Nat.pos_of_dvd_of_pos h hn) ((Nat.le_of_dvd hn h).trans hx)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu)
    (log_natCast_nonneg _)

theorem strip (hx : 0 < X) (hm : ¬ good X m) : vonMangoldt m ≤ removed X m := by
  unfold removed
  by_cases h : m.Prime
  · have hd : m ∣ X := Classical.byContradiction fun he => hm ⟨h,he⟩
    rw [if_pos (Nat.mem_primeFactors.mpr ⟨h,hd,hx.ne'⟩),vonMangoldt_apply_prime h]
    exact le_add_of_nonneg_left (ProperMass.nonneg _)
  rw [nonprime h]
  exact le_add_of_nonneg_right (by split <;> simp [log_natCast_nonneg])

theorem finite {B : ℝ} (hb : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*root n (1/8))
    (hb' : 0 ≤ B) (hx : 0 < X) (hp : p ∈ active X Y) (D : ℕ) :
    |region X Y p (stop X p) D - primes X Y p D| ≤
      B * root X (1/8) * log X * (8*(Nat.sqrt (stop X p):ℝ) + log X) := by
  have hl := log_natCast_nonneg X
  have hr : 0 ≤ root X (1/8) := by unfold root; positivity
  have h0 : 0 ≤ B * root X (1/8) * log X := by positivity
  rw [region,primes,sum_filter,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (removed_mass hx Y (stop X p)) h0)
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  split
  · rename_i he
    rw [vonMangoldt_apply_prime he.1,sub_self,abs_zero]
    exact mul_nonneg h0 (removed_pos X m)
  · rename_i he
    obtain ⟨hu,hp'⟩ := PowerLift.extent hp hm
    rw [sub_zero,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul (pointwise hb hb' (by omega : 0 < X-p*m) (Nat.sub_le _ _) D)
      (strip hx he) vonMangoldt_nonneg h0

theorem room {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → ∀ p ∈ active X (cut X ε),
      root X (1/8) * log X * (log X)^A ≤ √(stop X p:ℝ) ∧ log X ≤ √(stop X p:ℝ) := by
  filter_upwards [geometry,window,margin (A+1) (1/24) (by norm_num)] with X h hw hm
  intro ε h0 h1 p hp
  have hg := (hw ε h0 h1).1
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hg.pos
  have hl : 1 ≤ log X := by linarith [hg.big]
  have hh : root X (1/3) ≤ stop X p := (Nat.lt_floor_add_one _).le.trans
    (by exact_mod_cast ((h ε h0 h1).1.trans_lt (bounds hp).2.2.1))
  have hr : root X (1/6) ≤ √(stop X p:ℝ) := by
    apply le_trans _ (Real.sqrt_le_sqrt hh)
    rw [sqrt_eq_rpow,root,root,← Real.rpow_mul (by positivity)]
    norm_num
  have hpos : 0 < log X := by linarith
  have hh' : root X (1/8) * log X * (log X)^A ≤ √(stop X p:ℝ) := by
    rw [mul_assoc,mul_comm (log X) _,← Real.rpow_add_one hpos.ne']
    apply (mul_le_mul_of_nonneg_left (hm.trans (half_le_self (by unfold root; positivity)))
      (by unfold root; positivity : 0 ≤ root X (1/8))).trans
    unfold root
    rw [← rpow_add (by positivity),show (1:ℝ)/8+1/24=1/6 by norm_num]
    exact hr
  have hb : 1 ≤ root X (1/8) := one_le_rpow hx (by norm_num)
  exact ⟨hh',((le_mul_of_one_le_left hpos.le hb).trans (le_mul_of_one_le_right
    (by positivity) (one_le_rpow hl ha.le))).trans hh'⟩

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      let Y := cut X ε
      ∀ p ∈ active X Y, ∀ D : ℕ, |region X Y p (stop X p) D - primes X Y p D| ≤
        K*(stop X p:ℝ)/(log X)^A := by
  obtain ⟨B,hb,hB⟩ := Paper4Divisors.divisor_growth
  refine ⟨9*B,by positivity,?_⟩
  filter_upwards [room ha,window] with X h hw
  intro ε h0 h1 Y p hp D
  have hg := (hw ε h0 h1).1
  have hl : 0 < log X := by linarith [hg.big]
  obtain ⟨hr,ht⟩ := h ε h0 h1 p hp
  have hs : (Nat.sqrt (stop X p):ℝ) ≤ √(stop X p:ℝ) := by
    apply le_sqrt_of_sq_le
    exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt (stop X p)))
  have hu : 8*(Nat.sqrt (stop X p):ℝ) + log X ≤ 9*√(stop X p:ℝ) := by linarith
  apply (finite hB hb.le hg.pos hp D).trans
  have hz : 0 ≤ root X (1/8) := by unfold root; positivity
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B * root X (1/8) * log X)).trans
  rw [le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 9*B*√(stop X p:ℝ))
  linear_combination hh + 9*B * Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (stop X p))

end

#print axioms pointwise
#print axioms strip
#print axioms finite
#print axioms room
#print axioms uniform
end GoldbachZfcReduction.RoughThin
