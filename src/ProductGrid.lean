import ShiftBridge
import ProductLevel

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductGrid
noncomputable section
open Filter Finset Real DualPairs DualCounting ShiftBad SquareScales ShiftWave
open UniformTransfer QuarterRange CollarPower RoughTail PowerWindow
open scoped Classical

theorem remove {T X D : ℕ} (hd : 1 ≤ D) {ε : ℝ} (hs : rows X (cut X ε) ⊆ domain T) :
    |moving T D (fun n => cut n ε) X - ProductLow.tail X (cut X ε) D| ≤
      ∑ z ∈ bad T X, |atom D z X| := by
  have eq : ProductLow.tail X (cut X ε) D =
      ∑ z ∈ (domain T).filter (fun z => z ∈ rows X (cut X ε)), atom D z X := by
    have hh : (domain T).filter (fun z => z ∈ rows X (cut X ε)) = rows X (cut X ε) := by
      ext z
      exact mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩
    rw [hh,rows,sum_sigma]
    simp only [ProductLow.tail,RoughPrimeSum.pure,RoughThin.primes,atom,ShiftFibres.index,mul_comm]
  rw [eq,moving,RankMax.tail,sum_filter,← sum_sub_distrib,bad,sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z h => ?_
  obtain ⟨_,hp,hm,_⟩ := mem_filter.mp h
  by_cases hu : z.1*z.2+2 ≤ X
  · by_cases h1 : cut X ε < z.1 ∧ cut X ε < z.2
    · by_cases h2 : z.1 ∣ X ∨ z.2 ∣ X
      · have hh : z ∉ rows X (cut X ε) := by rw [mem_rows]; tauto
        rw [if_neg hh,if_pos h2,if_pos (lt_min h1.1 h1.2),sub_zero]
      · have hh : z ∈ rows X (cut X ε) := (mem_rows _).mpr
          ⟨h1.1,h1.2,hu,hp,hm,not_or.mp h2⟩
        simp [hh,h2,h1.1,h1.2]
    · have hh : z ∉ rows X (cut X ε) := by rw [mem_rows]; tauto
      rw [if_neg hh,if_neg (mt lt_min_iff.mp h1),sub_zero,abs_zero]
      split <;> simp
  have hh : z ∉ rows X (cut X ε) := by rw [mem_rows]; tauto
  have hs : X-z.1*z.2 ≤ D := by omega
  simp [hh,atom,ShiftFibres.index,RoughTail.zero hs]

theorem sparse {A : ℝ} (_ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℕ in atTop, ∀ X ∈ block T, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ D : ℕ, 1 ≤ D →
      |moving T D (fun n => cut n ε) X - ProductLow.tail X (cut X ε) D| ≤ K * scale T A := by
  obtain ⟨B,hb,hB⟩ := Paper4Divisors.divisor_growth
  refine ⟨8*B,by positivity,?_⟩
  filter_upwards [absorb A,margin (A+2) (1/8) (by norm_num),
    DualMean.eventual geometry,DualMean.eventual window] with T ht hm hg hw
  intro X hx ε h0 h1 D hd
  obtain ⟨hlow,hu,_⟩ := inside hx
  have hp : 0 < X := (mem_Icc.mp (subset _ _ hx)).1
  have hT : 0 < (T:ℝ) := by exact_mod_cast hp.trans_le hu
  have hl : 0 < log T := by linarith [ht.2.1]
  have hr : 0 ≤ root T (1/8) := by unfold root; positivity
  apply (remove hd (cover (hw X hlow ε h0 h1).1 (hg X hlow ε h0 h1).1 hu hlow)).trans
  apply le_trans (b:=∑ _z ∈ bad T X, log T*(B*root T (1/8)*log T))
  · refine sum_le_sum fun z hz => ?_
    have hs := (mem_filter.mp hz).1
    rw [atom,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
    exact mul_le_mul (log_le_log (by exact_mod_cast (mem_filter.mp hs).2.2.1.pos)
      (by exact_mod_cast second z hs)) (DualExceptions.point hb.le hB hu _ _) (abs_nonneg _) hl.le
  rw [sum_const,nsmul_eq_mul,scale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hv : root T (1/8)*(log T)^A*(log T)^2 ≤ root T (1/4) := by
    rw [mul_assoc,show (log T)^A*(log T)^2 = (log T)^(A+2) by rw [rpow_add hl]; norm_cast]
    apply (mul_le_mul_of_nonneg_left (hm.trans (half_le_self hr)) hr).trans
    rw [root,← rpow_add hT,show (1:ℝ)/8+1/8=1/4 by norm_num]
    rfl
  have ht' := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (bad T X).card)
  linarith only [mul_le_mul_of_nonneg_right (ht'.trans (number hp hu hl)) hb.le]

end

#print axioms remove
#print axioms sparse
end GoldbachZfcReduction.ProductGrid
