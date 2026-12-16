import PowerResidual

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerExchange
noncomputable section
open Finset Filter Real PowerLengths PowerWindow PowerDensities CollarPower SquareScales
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

def sumRegion (X Y : ℕ) (f : ℕ → ℕ → ℝ) :=
    ∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y (stop X p), f p m

variable {X Y p : ℕ}

theorem row (hp : Y < p) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc Y (stop X p), f m =
      ∑ m ∈ Ioc Y X, if p*m ≤ X-2 then f m else 0 := by
  rw [← sum_filter]
  have ht : Ioc Y (stop X p) = (Ioc Y X).filter fun m => p*m ≤ X-2 := by
    ext m
    have h : 0 < p := by omega
    have hu : stop X p ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    simp only [mem_filter,mem_Ioc,stop,Nat.le_div_iff_mul_le h]
    rw [Nat.mul_comm m p]
    exact ⟨fun a => ⟨⟨a.1,le_trans ((Nat.le_div_iff_mul_le h).mpr
      (by rw [Nat.mul_comm]; exact a.2)) hu⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩
  rw [ht]

theorem swap (X Y : ℕ) (f : ℕ → ℕ → ℝ) :
    sumRegion X Y f = sumRegion X Y (fun p m => f m p) := by
  have he : ∀ g : ℕ → ℕ → ℝ, sumRegion X Y g =
      ∑ p ∈ Ioc Y X, ∑ m ∈ Ioc Y X, if p*m ≤ X-2 then g p m else 0 :=
    fun g => sum_congr rfl fun p hp => row (mem_Ioc.mp hp).1 (g p)
  rw [he,he,sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by rw [Nat.mul_comm]

theorem wide :
    ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 → (log X)^4 ≤ (cut X ε:ℝ) := by
  filter_upwards [geometry,margin 4 (1/3) (by norm_num),window] with X h hm hw
  intro ε h0 h1
  have h2 : (2:ℝ) ≤ cut X ε := by exact_mod_cast (hw ε h0 h1).1.low
  have hu : root X (1/3) < (cut X ε:ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ (h ε h0 h1).1)
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast] at hm
  linarith

theorem correction (h : Good X Y) (hw : (log X)^4 ≤ (Y:ℝ)) (n : ℕ) :
    ∑ p ∈ Ioc Y n, removed X p ≤ 9*(n:ℝ)/(log X)^2 := by
  have hl : 12 ≤ log X := h.big
  have hp : 0 < log X := by linarith
  by_cases hn : Y < n
  · have hn' : (Y:ℝ) ≤ n := by exact_mod_cast hn.le
    have hu : (Nat.sqrt n:ℝ)^2 ≤ n := by
      exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt n))
    have h1 : (Nat.sqrt n:ℝ)*(log X)^2 ≤ n := by
      nlinarith only [hu,hw,hn',sq_nonneg ((Nat.sqrt n:ℝ)-(log X)^2)]
    apply (removed_mass h.pos Y n).trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h1,hw,hn',show (log X)^3 ≤ (log X)^4 from
      pow_le_pow_right₀ (by linarith) (by norm_num)]
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hn),sum_empty]
    positivity

theorem mass (h : Good X Y) :
    ∑ m ∈ Ioc Y X, vonMangoldt m * (stop X m:ℝ) ≤ 2*(X:ℝ)*log X := by
  have hl := h.big
  have hu : PowerLogMass.mass X ≤ 2*log X := by
    linarith [(abs_le.mp (PowerLogMass.approx (n:=X) h.pos)).2]
  apply le_trans _ ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) X)).trans
    (le_of_eq (by ring)))
  rw [PowerLogMass.mass,mul_sum]
  have hf : Ioc Y X ⊆ Icc 1 X := fun _ hm =>
    mem_Icc.mpr ⟨by linarith [(mem_Ioc.mp hm).1],(mem_Ioc.mp hm).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf
    (fun m _ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))))
  refine sum_le_sum fun m hm => ?_
  have hm' : 0 < m := by linarith [(mem_Ioc.mp hm).1]
  have hs : (stop X m:ℝ) ≤ (X:ℝ)/m := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self (X-2) m).trans (Nat.sub_le X 2)
  exact (mul_le_mul_of_nonneg_left hs vonMangoldt_nonneg).trans (le_of_eq (by ring))

theorem budget (h : Good X Y) (hw : (log X)^4 ≤ (Y:ℝ)) :
    sumRegion X Y (fun p m => removed X p * vonMangoldt m) ≤ 18*X/log X := by
  have hl : 0 < log X := by linarith [h.big]
  rw [swap,sumRegion]
  have ht := mul_le_mul_of_nonneg_left (mass h) (by positivity : 0 ≤ 9/(log X)^2)
  apply le_trans _ (ht.trans (le_of_eq (by field_simp; ring)))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (correction h hw _) vonMangoldt_nonneg).trans
    (le_of_eq (by ring))

end

#print axioms row
#print axioms swap
#print axioms wide
#print axioms correction
#print axioms mass
#print axioms budget
end GoldbachZfcReduction.PowerExchange
