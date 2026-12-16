import RootMobius
import RootProducts

set_option autoImplicit false
namespace GoldbachZfcReduction.RootCorr
noncomputable section
open Finset Real Filter RootProducts ProductSigns
open scoped Classical

def summand (X q v n : ℕ) : ℝ :=
  if n ≤ v ∧ q ∣ X-n then signAt ((X-n)/q) else 0

def corr (X Y Z R q v : ℕ) : ℝ :=
  ∑ n ∈ products X Y Z R, summand X q v n

variable {X Y Z R q n : ℕ}

theorem unit (k : ℕ) : |signAt k| ≤ 1 := by
  unfold signAt
  split <;> simp [abs_pow]

theorem count (hq : 0 < q) (X Y Z R v : ℕ) :
    ((products X Y Z R).filter (fun n => n ≤ v ∧ q ∣ X-n)).card ≤ X/q := by
  let s := (products X Y Z R).filter (fun n => n ≤ v ∧ q ∣ X-n)
  have hi : Set.InjOn (fun n => X-n) (s : Set ℕ) := by
    intro n hn m hm he
    have h1 := (bounds (mem_filter.mp hn).1).2.1
    have h2 := (bounds (mem_filter.mp hm).1).2.1
    dsimp only at he
    omega
  rw [← card_image_of_injOn hi,← ChebyshevBudget.multiple_count X q hq]
  refine card_le_card ?_
  intro a ha
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
  obtain ⟨hs,_,hd⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt (bounds hs).2.1,Nat.sub_le X n⟩,hd⟩

theorem bound (hq : 0 < q) (X Y Z R v : ℕ) : |corr X Y Z R q v| ≤ (X:ℝ)/q := by
  rw [corr]
  simp only [summand,← sum_filter]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun _ _ => unit _)
  rw [sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right q (count hq X Y Z R v)).trans (Nat.div_mul_le_self X q)

theorem coprime (hn : n ∈ products X Y Z R) (hd : q ∣ X-n) : q.Coprime X := by
  have h := bounds hn
  exact ((Nat.coprime_self_sub_right h.2.1.le).mpr h.2.2.2.2.symm).symm.of_dvd_left hd

theorem vanish (h : ¬q.Coprime X) (Y Z R v : ℕ) : corr X Y Z R q v = 0 := by
  unfold corr
  apply sum_eq_zero
  intro n hn
  unfold summand
  exact if_neg fun he => h (coprime hn he.2)

end

#print axioms unit
#print axioms count
#print axioms bound
#print axioms coprime
#print axioms vanish
end GoldbachZfcReduction.RootCorr
