import SplitLambda

set_option autoImplicit false
namespace GoldbachZfcReduction.ReversePrime
noncomputable section
open Finset Real Filter BVCharacter ProgressionBridge LevelHalf RoughPrimitive
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def fee (X q : ℕ) := 2*select (family X) q + 2*log X

variable {X q N : ℕ}

theorem nonneg (X q : ℕ) : 0 ≤ fee X q := by
  have := RoughMoment.nonnegative (family_nonneg X q)
  have := log_natCast_nonneg X
  unfold fee; positivity

theorem reflect (hq : 0 < q) (hn : q*N < X) :
    (∑ b ∈ Ioc 0 N, vonMangoldt (X-q*b)) =
      prefixSum X q (X-1) - prefixSum X q (X-q*N-1) := by
  let S := fun t => (Icc 1 t).filter (fun n => Nat.ModEq q n X)
  have h : S (X-q*N-1) ⊆ S (X-1) := by
    intro n hm
    simp only [S,mem_filter,mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1,by omega⟩,hm.2⟩
  change _ = ∑ n ∈ S (X-1), vonMangoldt n - ∑ n ∈ S (X-q*N-1), vonMangoldt n
  rw [← sum_sdiff_eq_sub h]
  apply sum_bij (fun b _ => X-q*b)
  · intro b hb
    obtain ⟨hb,hb'⟩ := mem_Ioc.mp hb
    have hl := Nat.mul_pos hq hb
    have hu := Nat.mul_le_mul_left q hb'
    simp only [mem_sdiff,S,mem_filter,mem_Icc]
    refine ⟨⟨⟨by omega,by omega⟩,(Nat.modEq_iff_dvd' (Nat.sub_le X _)).mpr ?_⟩,by omega⟩
    rw [Nat.sub_sub_self (by omega : q*b ≤ X)]
    exact dvd_mul_right q b
  · intro b hb c hc hbc
    have h1 := Nat.mul_le_mul_left q (mem_Ioc.mp hb).2
    have h2 := Nat.mul_le_mul_left q (mem_Ioc.mp hc).2
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  · intro n hm
    simp only [mem_sdiff,S,mem_filter,mem_Icc] at hm
    have hd := (Nat.modEq_iff_dvd' (show n ≤ X by omega)).mp hm.1.2
    have hlow : ¬ n ≤ X-q*N-1 := fun h => hm.2 ⟨⟨hm.1.1.1,h⟩,hm.1.2⟩
    obtain ⟨b,hb⟩ := hd
    refine ⟨b,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < q*b),?_⟩,by omega⟩
    exact Nat.le_of_mul_le_mul_left (by omega : q*b ≤ q*N) hq
  · intro b hb; rfl

theorem prefixBound (he : Even X) (hq : 0 < q) (hs : Squarefree q) {t : ℕ} (ht : t ≤ X) (hx : 1 ≤ X) :
    |prefixSum X q t - t*localFactor X q| ≤ select (family X) q + log X := by
  by_cases hc : Nat.Coprime q X
  · have ho := Nat.coprime_two_right.mp (hc.of_dvd_right (even_iff_two_dvd.mp he))
    rw [select,if_pos ⟨hs,ho⟩]
    exact (BVCharacter.estimate hq hc ht).trans (le_add_of_nonneg_right (log_natCast_nonneg _))
  rw [localFactor,if_neg hc,mul_zero,sub_zero,prefixSum,abs_of_nonneg
    (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  apply le_trans _ (le_add_of_nonneg_left (RoughMoment.nonnegative (family_nonneg X q)))
  exact BadModulus.psi_nonunit hx hc _ fun n hn =>
    ⟨(mem_Icc.mp (mem_filter.mp hn).1).2.trans ht,(mem_filter.mp hn).2⟩

theorem estimateSum (he : Even X) (hq : 0 < q) (hs : Squarefree q) (hn : q*N < X) :
    |∑ b ∈ Ioc 0 N, (vonMangoldt (X-q*b) - q*localFactor X q)| ≤ fee X q := by
  have hx : 1 ≤ X := by omega
  have h1 := abs_le.mp (prefixBound he hq hs (Nat.sub_le X 1) hx)
  have h2 := abs_le.mp (prefixBound he hq hs (show X-q*N-1 ≤ X by omega) hx)
  have ha : ((X-1:ℕ):ℝ) = ((X-q*N-1:ℕ):ℝ) + q*N := by
    exact_mod_cast (show X-1 = X-q*N-1+q*N by omega)
  rw [sum_sub_distrib,reflect hq hn,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,fee,abs_le]
  rw [ha] at h1
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

end

#print axioms nonneg
#print axioms reflect
#print axioms prefixBound
#print axioms estimateSum
end GoldbachZfcReduction.ReversePrime
