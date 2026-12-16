import Paper7PowerMain

set_option autoImplicit false
namespace GoldbachZfcReduction.PowerPrefix
noncomputable section
open Filter Finset Real PowerAbel PowerBilinear Paper7Series PowerLengths
open CollarPower PowerWindow Paper7PowerCut Asymptotics
open ArithmeticFunction (vonMangoldt)

def row (X Y p : ℕ) :=
    ∑ m ∈ Ioc Y (stop X p), vonMangoldt p * vonMangoldt m * (vonMangoldt (X-p*m) - singular X)

def partialMass (X Y u : ℕ) := ∑ p ∈ Ioc Y u, row X Y p

theorem abel {f : ℕ → ℝ} {B : ℝ} {Y U : ℕ} (hy : 2 ≤ Y) (hu : Y ≤ U)
    (hf : ∀ n : ℕ, Y ≤ n → n ≤ U → |∑ p ∈ Ioc Y n, f p| ≤ B) :
    |∑ p ∈ Ioc Y U, f p*invLog p| ≤ B*invLog Y := by
  have hd (n : ℕ) (h : Y ≤ n) (hn : n ≤ U) :
      |(∑ p ∈ Ioc Y n, f p*invLog p) - (∑ p ∈ Ioc Y n, f p)*invLog n| ≤
        B*(invLog Y-invLog n) := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have he : Ioc Y (n+1) = insert (n+1) (Ioc Y n) := by ext; simp; omega
      have hv := (PowerAbel.step (hy.trans h)).1
      have ha := ih (by omega)
      have hb := mul_le_mul_of_nonneg_right (hf n h (by omega)) (sub_nonneg.mpr hv)
      rw [← abs_of_nonneg (sub_nonneg.mpr hv),← abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)] at hb
      rw [he,sum_insert (by simp),sum_insert (by simp)]
      obtain ⟨h1,h2⟩ := abs_le.mp ha
      obtain ⟨h3,h4⟩ := abs_le.mp hb
      rw [abs_le]
      constructor <;> linarith only [h1,h2,h3,h4]
  have hl : 0 ≤ invLog U := inv_nonneg.mpr (log_natCast_nonneg _)
  have ha := hd U hu le_rfl
  have hb := mul_le_mul_of_nonneg_right (hf U hu le_rfl) hl
  rw [← abs_of_nonneg hl,← abs_mul,abs_of_nonneg hl] at hb
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  obtain ⟨h3,h4⟩ := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]

theorem formula (X Y : ℕ) :
    corr X Y = ∑ p ∈ Ioc Y X, row X Y p * invLog p := by
  rw [corr,PowerExchange.sumRegion]
  refine sum_congr rfl fun p _ => ?_
  rw [row,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [term,invLog,div_eq_mul_inv]
  ring

theorem bound {X Y : ℕ} (h : Good X Y) {B : ℝ}
    (hf : ∀ n : ℕ, Y ≤ n → n ≤ X → |partialMass X Y n| ≤ B) :
    |corr X Y| ≤ 4*B/log X := by
  have hy := (le_max_left Y _).trans h.top
  have hl : 0 < log X := by linarith [h.big]
  have hp : 0 < log Y := by linarith [h.wide]
  have hb := (abs_nonneg _).trans (hf Y le_rfl hy)
  rw [formula]
  apply (abel (f:=row X Y) h.low hy hf).trans
  rw [invLog,← div_eq_mul_inv,div_le_div_iff₀ hp hl]
  linarith only [mul_le_mul_of_nonneg_left h.wide hb]

def cancellation (ε : ℝ) :=
    ∀ c : ℝ, 0 < c → ∀ᶠ X : ℕ in atTop ⊓ Filter.principal {n : ℕ | Even n},
      ∀ u : ℕ, cut X ε ≤ u → u ≤ X → |partialMass X (cut X ε) u| ≤ c*X*log X

theorem sufficient {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/6) (h : cancellation ε) :
    expansion value ε (coeff ε) := by
  apply (Paper7PowerMain.exact_iff h0 h1).mpr
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [h (c/4) (by positivity),PowerWindow.window.filter_mono inf_le_left] with X hf hw
  have hg := (hw ε h0 h1).1
  have hl : 0 < log X := by linarith [hg.big]
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  exact (bound hg hf).trans (le_of_eq (by field_simp))

theorem endpoint (X : ℕ) : value X 0 = 0 := by
  have hs : √(X:ℝ) < (cut X 0:ℝ)+1 := by
    rw [cut,SquareScales.root,sub_zero,← Real.sqrt_eq_rpow]
    exact Nat.lt_floor_add_one _
  have hv : X < (cut X 0+1)^2 := by
    have hh := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    exact_mod_cast hh
  have ht : WeightedPan.dual X (cut X 0) ≤ cut X 0 := by
    rw [WeightedPan.dual]
    by_contra! h
    have hu := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp h
    rw [sq] at hv
    exact (not_le.mpr hv) (hu.trans (Nat.sub_le _ _))
  simp [value,Paper7Balanced.balanced,Paper7Balanced.rows,Ioc_eq_empty_of_le ht]

end

#print axioms abel
#print axioms formula
#print axioms bound
#print axioms sufficient
#print axioms endpoint
end GoldbachZfcReduction.PowerPrefix
