import ChebyshevBudget
import LevelHalf

/- Count proper prime powers with their true logarithmic weights. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.ProperMass
noncomputable section
open Finset ArithmeticFunction ChebyshevBudget WeightedPan

def proper (m : ℕ) : ℝ := bad m * vonMangoldt m
def charge (m y : ℕ) : ℝ :=
  (if m = y^2 then vonMangoldt y else 0) +
  (if m = y^2*y.minFac then vonMangoldt y else 0)

theorem nonneg (m : ℕ) : 0 ≤ proper m := by
  unfold proper bad
  split <;> simp [vonMangoldt_nonneg]

theorem charge_nonneg (m y : ℕ) : 0 ≤ charge m y := by
  unfold charge
  exact add_nonneg (by split <;> simp [vonMangoldt_nonneg])
    (by split <;> simp [vonMangoldt_nonneg])

theorem encode_mass {m X : ℕ} (hm : m ≤ X) :
    proper m ≤ ∑ y ∈ Icc 1 (Nat.sqrt X), charge m y := by
  by_cases hz : proper m = 0
  · rw [hz]
    exact sum_nonneg fun _ _ => charge_nonneg _ _
  have hbad : bad m = 1 := by
    unfold proper bad at hz
    unfold bad
    split <;> simp_all
  obtain ⟨p,k,hp,hk,he⟩ := power_support hz
  let j := k/2
  have hj : j ≠ 0 := by unfold j; omega
  have hy : p^j ∈ Icc 1 (Nat.sqrt X) := by
    rw [mem_Icc,Nat.le_sqrt',← pow_mul]
    exact ⟨pow_pos hp.pos _,(Nat.pow_le_pow_right hp.pos
      (by unfold j; omega : j*2 ≤ k)).trans (he.le.trans hm)⟩
  refine le_trans ?_ (single_le_sum (f:=charge m) (fun _ _ => charge_nonneg _ _) hy)
  have hv : proper m = vonMangoldt (p^j) := by
    rw [proper,hbad,one_mul,← he,vonMangoldt_apply_pow (by omega : k ≠ 0),
        vonMangoldt_apply_pow hj]
  rw [hv,charge]
  by_cases h : k = j*2
  · have hm' : m = (p^j)^2 := by rw [← pow_mul,← h,he]
    rw [if_pos hm']
    exact le_add_of_nonneg_right (by split <;> simp [vonMangoldt_nonneg])
  · have ho : k = j*2+1 := by unfold j at *; omega
    have hm' : m = (p^j)^2*(p^j).minFac := by
      rw [Nat.pow_minFac hj,hp.minFac_eq,← pow_mul,← pow_succ,← ho,he]
    rw [if_pos hm']
    exact le_add_of_nonneg_left (by split <;> simp [vonMangoldt_nonneg])

theorem proper_mass (X : ℕ) :
    (∑ m ∈ Icc 1 X, proper m) ≤ 2*psiSum (Nat.sqrt X) := by
  calc
    _ ≤ ∑ m ∈ Icc 1 X, ∑ y ∈ Icc 1 (Nat.sqrt X), charge m y :=
      sum_le_sum fun _ h => encode_mass (mem_Icc.mp h).2
    _ ≤ _ := by
      rw [sum_comm,psiSum,mul_sum]
      refine sum_le_sum fun y _ => ?_
      unfold charge
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',two_mul]
      exact add_le_add (by split <;> simp [vonMangoldt_nonneg])
        (by split <;> simp [vonMangoldt_nonneg])

theorem mass_bound (X : ℕ) :
    (∑ m ∈ Icc 1 X, proper m) ≤ 8*Real.log 2*(Nat.sqrt X:ℝ) := by
  linarith [proper_mass X,chebyshev (Nat.sqrt X)]

theorem reflect_bound (X : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ n ∈ Icc 1 (X-2), f (X-n)) ≤ ∑ m ∈ Icc 1 X, f m := by
  let J := Icc 1 (X-2)
  have hi : Set.InjOn (fun n => X-n) J := by
    intro n hn m hm he
    obtain ⟨_,_⟩ := mem_Icc.mp hn
    obtain ⟨_,_⟩ := mem_Icc.mp hm
    dsimp at he
    omega
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨_,_⟩ := mem_Icc.mp hn
    rw [mem_Icc]
    omega
  · exact fun _ _ _ => hf _

theorem log_bound {X m : ℕ} (h : 0 < m) (hu : m ≤ X) :
    vonMangoldt m ≤ Real.log X :=
  vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hu))

theorem powers_sharp (X : ℕ) (hx : 1 ≤ X) :
    powers X ≤ 8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X := by
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  calc
    _ ≤ (∑ n ∈ Icc 1 (X-2), proper (X-n)) * Real.log X := by
      rw [sum_mul,powers]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      rw [mul_assoc,mul_comm (proper (X-n))]
      exact mul_le_mul_of_nonneg_right (log_bound hl (by omega)) (nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((reflect_bound X proper nonneg).trans (mass_bound X)) hL

/-- The improvement applies to any cutoff Y and any progression ceiling E. -/
theorem deleted_sharp (X E Y : ℕ) (hx : 1 ≤ X) :
    (∑ e ∈ Icc 2 E, |(∑ n ∈ Icc 1 (X-2), vonMangoldt n * Paper7Cut.cell (X-n) e Y) -
      ∑ n ∈ Icc 1 (X-2), DeletedPowers.gzero X n * Paper7Cut.cell (X-n) e Y|) ≤
      8*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X := by
  calc
    _ ≤ ∑ e ∈ Icc 2 E, ∑ n ∈ Icc 1 (X-2),
        |(vonMangoldt n - DeletedPowers.gzero X n) * Paper7Cut.cell (X-n) e Y| := by
      refine sum_le_sum fun e _ => ?_
      simp only [← sum_sub_distrib,← sub_mul]
      exact abs_sum_le_sum_abs _ _
    _ ≤ powers X := by
      rw [sum_comm]
      exact sum_le_sum fun n _ => DeletedPowers.row_cost X n E Y
    _ ≤ _ := powers_sharp X hx

theorem primes_of_smaller_margin {X : ℕ} (hx : 1 ≤ X)
    (h : 16*Real.log 2*(Nat.sqrt X:ℝ)*Real.log X < Paper7Cut.R X) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=X := by
  by_contra hn
  have hL := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
  have hu : Paper7Cut.R X ≤ powers X + (∑ n ∈ Icc 1 X, proper n)*Real.log X := by
    rw [Paper7Cut.remove_end,powers]
    refine le_trans (b := (∑ n ∈ Icc 1 (X-2), vonMangoldt n * bad (X-n) * vonMangoldt (X-n)) +
      (∑ n ∈ Icc 1 (X-2), proper n)*Real.log X) ?_ ?_
    · rw [sum_mul,← sum_add_distrib]
      refine sum_le_sum fun n hnm => ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp hnm
      have he : 0 < X-n := by omega
      by_cases hc : Squarefree (X-n)
      · rw [bad,if_pos hc,mul_zero,zero_mul,zero_add]
        by_cases hz : vonMangoldt (X-n) = 0
        · rw [hz,mul_zero]; exact mul_nonneg (nonneg _) hL
        have hq := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hc,vonMangoldt_ne_zero_iff.mp hz⟩
        by_cases ho : vonMangoldt n = 0
        · rw [ho,zero_mul]; exact mul_nonneg (nonneg _) hL
        have hs : ¬Squarefree n := fun hsf => hn ⟨n,X-n,
          Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf,vonMangoldt_ne_zero_iff.mp ho⟩,hq,by omega⟩
        rw [proper,bad,if_neg hs,one_mul]
        exact mul_le_mul_of_nonneg_left (log_bound he (Nat.sub_le _ _)) vonMangoldt_nonneg
      · rw [bad,if_neg hc,mul_one]
        exact le_add_of_nonneg_right (mul_nonneg (nonneg _) hL)
    · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hL)
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun _ hm => mem_Icc.mpr ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans (Nat.sub_le _ _)⟩
      · exact fun _ _ _ => nonneg _
  linarith [powers_sharp X hx,mul_le_mul_of_nonneg_right (mass_bound X) hL]

end

#print axioms nonneg
#print axioms charge_nonneg
#print axioms encode_mass
#print axioms proper_mass
#print axioms mass_bound
#print axioms reflect_bound
#print axioms log_bound
#print axioms powers_sharp
#print axioms deleted_sharp
#print axioms primes_of_smaller_margin
end GoldbachZfcReduction.ProperMass
