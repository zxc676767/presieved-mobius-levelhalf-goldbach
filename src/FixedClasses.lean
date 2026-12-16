import PairGrowth

/- An even target in the desired residue class suffices for each fixed odd w. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.FixedClasses
noncomputable section
open Finset Filter ProgressionBridge SquareScales UniformTransfer PairRectangle
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

theorem grows (w : ℕ) : ∀ᶠ X : ℕ in atTop, w ≤ level X 1 := by
  have hr := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (w:ℝ))
  filter_upwards [hr,margin (2*1+22) (1/4) (by norm_num),eventually_ge_atTop 2] with X hw ht hx
  have hp : (1:ℝ) < X := by exact_mod_cast (show 1 < X from hx)
  have hl := Real.log_pos hp
  have hx' : (0:ℝ) < X := by linarith
  change (w:ℝ) ≤ root X (1/4) at hw
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity),Real.sqrt_eq_rpow,show (1:ℝ)/2=1/4+1/4 by norm_num,
    Real.rpow_add hx']
  exact mul_le_mul hw (ht.trans (show root X (1/4)/2 ≤ root X (1/4) by linarith [Nat.cast_nonneg (α:=ℝ) w]))
    (by positivity) (by positivity)

theorem target {w a N : ℕ} (hw : 2 ≤ w) (ho : Odd w) (hn : w ≤ N) (ha : a ∈ units w) :
    ∃ X : ℕ, N ≤ X ∧ X ≤ (1+3*w)*N ∧ Even X ∧ Nat.Coprime w X ∧ X % w = a := by
  obtain ⟨ha',hc⟩ := mem_filter.mp ha
  have ht := mem_range.mp ha'
  refine ⟨a + (2*N+a)*w,?_,?_,?_,(Nat.coprime_add_mul_right_right _ _ _).mpr hc,?_⟩
  · have := Nat.le_mul_of_pos_right (2*N+a) (by omega : 0 < w)
    omega
  · have h := Nat.mul_le_mul_right w (by omega : 2*N+a ≤ 3*N)
    nlinarith
  · obtain ⟨k,hk⟩ := ho
    exact ⟨N*w+a*(k+1),by rw [hk]; ring⟩
  · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht]

theorem discard {X N w a : ℕ} (hn : 1 ≤ N) (ha : X % w = a) :
    prefixSum X w N ≤ mass w a N + Real.log (3*N:ℕ) := by
  have hv : prefixSum (2*N) 2 N ≤ Real.log (3*N:ℕ) := by
    have hc : ¬ Nat.Coprime 2 (2*N) := by simp [Nat.Coprime,Nat.gcd_mul_right]
    apply le_trans _ (Real.log_le_log (by positivity : 0 < (↑(2*N:ℕ):ℝ))
      (by exact_mod_cast (by omega : 2*N ≤ 3*N) : (↑(2*N:ℕ):ℝ) ≤ (↑(3*N:ℕ):ℝ)))
    apply BadModulus.psi_nonunit (by omega : 1 ≤ 2*N) hc
    intro i hi
    obtain ⟨hi',hm⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hi').2.trans (by omega),hm⟩
  apply le_trans _ (add_le_add le_rfl hv)
  simp only [mass,row,prefixSum,sum_filter,← sum_add_distrib,Nat.ModEq,ha]
  refine sum_le_sum fun i _ => ?_
  have hp : 0 ≤ vonMangoldt i := vonMangoldt_nonneg
  have he : Odd i ↔ i % 2 = 1 := Nat.odd_iff
  simp only [he]
  split_ifs <;> first | omega | linarith

theorem prefix_error {w X N : ℕ} {B : ℝ} {F : ℕ → ℝ}
    (hw : 2 ≤ w) (hq : w ≤ level X 1) (hc : Nat.Coprime w X)
    (hn : N ≤ X) (hu : X ≤ (1+3*w)*N) (hn' : 1 ≤ N)
    (hl : 1 ≤ Real.log N) (hb : 0 ≤ B)
    (hf : PrefixInput X (level X 1) (2*1+5) B F) :
    |prefixSum X w N - (N:ℝ)/w.totient| ≤ B*((1:ℝ)+3*w)*scale N 1 := by
  have hm := mem_Icc.mpr ⟨hw,hq⟩
  have ht := hf.bounds.coprime w hm hc N hn
  rw [LevelHalf.localFactor,if_pos hc,← div_eq_mul_inv] at ht
  apply (ht.trans ((single_le_sum (fun i hi => hf.bounds.nonneg i hi) hm).trans hf.total)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  have h1 := Real.log_le_log (by exact_mod_cast hn' : (0:ℝ) < N)
    (by exact_mod_cast hn : (N:ℝ) ≤ X)
  have hh := Real.rpow_le_rpow_of_exponent_le (hl.trans h1)
    (by norm_num : (1:ℝ) ≤ 2*1+5+1)
  rw [Real.rpow_one] at hh
  rw [scale,scale,Real.rpow_one,← mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg X)
    (by linarith : 0 < Real.log N) (h1.trans hh))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by linarith)

end

#print axioms grows
#print axioms target
#print axioms discard
#print axioms prefix_error
end GoldbachZfcReduction.FixedClasses
