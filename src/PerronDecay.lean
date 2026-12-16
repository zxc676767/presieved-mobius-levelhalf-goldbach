import PerronScales

set_option autoImplicit false
namespace GoldbachZfcReduction.PerronDecay
noncomputable section
open Complex intervalIntegral MeasureTheory PerronBox PerronSeries Filter

theorem balance {N : ℕ} {y R : ℝ} (hy : 2 ≤ y) (hr : 2 ≤ R) (hn : R ≤ N) :
    76*y/(R*R*y) + (180*(1/R)+60/(N:ℝ)+30/(R*R*y*(1/R))*(16/(1/y))) ≤ 796/R := by
  have hp : 0 < y := by linarith
  have hq : 0 < R := by linarith
  have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 60) hq hn
  have hu : 76*y/(R*R*y) ≤ 76/R := by
    rw [div_le_div_iff₀ (by positivity) hq]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ R by linarith)
      (show 0 ≤ R*y by positivity)]
  have hv : 30/(R*R*y*(1/R))*(16/(1/y)) = 480/R := by field_simp; ring
  linarith only [ht,hu,hv,show 180*(1/R) = 180/R by ring,
    show 76/R + (180/R+60/R+480/R) = 796/R by ring]

theorem ordinary_decay : OrdinaryRange.Decay := by
  intro c hc
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hk : 1 ≤ c+c+1 := by linarith
  refine ⟨796,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 2),
    hl.eventually ((tendsto_rpow_atTop hc).eventually (eventually_ge_atTop 2)),
    SquareScales.margin c 1 (by norm_num),hl.eventually (PerronScales.result hk)]
    with N hN hy hr hn h
  let y := Real.log N
  let R := y^c
  change 2 ≤ y at hy
  change 2 ≤ R at hr
  change ‖V (integrand y) (1/y) (y^(c+c+1))‖ ≤ 76*y/(y^(c+c+1)) at h
  rw [SquareScales.root,Real.rpow_one] at hn
  have hp : 0 < y := by linarith
  have hq : 0 < R := by linarith
  rw [Real.rpow_add hp,Real.rpow_one,Real.rpow_add hp] at h
  have hu : 1/y ≤ 1 := div_le_self (by norm_num) (by linarith)
  have ht : 2*(1/y) ≤ R*R*y := by
    have h1 : 1 ≤ R*R := by nlinarith
    linarith [le_mul_of_one_le_left hp.le h1]
  have hR : R ≤ (N:ℝ) := hn.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hs := PerronSharp.sharp hN (by positivity) hu ht (one_div_mul_cancel hp.ne')
    (by positivity : 0 < 1/R) (by rw [div_le_div_iff₀ hq (by norm_num)]; linarith)
  exact hs.trans ((add_le_add h le_rfl).trans (balance hy hr hR))

theorem theorem12 : Paper7Theorem12.Statement ∧ Paper7Theorem12.Window 22 :=
  Paper7FromOrdinary.theorem12 ordinary_decay

end

#print axioms balance
#print axioms ordinary_decay
#print axioms theorem12
end GoldbachZfcReduction.PerronDecay
