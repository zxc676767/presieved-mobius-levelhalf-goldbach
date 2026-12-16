import CollarGrowth
import CollarSift

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Collar
noncomputable section
open Filter Finset Real SquareScales Paper7Series Paper7Balanced Asymptotics

def contribution (X : ℕ) (A : ℝ) := balanced X ⌊cap X A⌋₊
def majorant (X : ℕ) (A : ℝ) :=
  (4*A+30)*log (log X)/log X * singular X * X
def constant := 2+96*CollarSift.K

theorem upper {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, 0 ≤ contribution X A ∧ contribution X A ≤ constant*majorant X A := by
  filter_upwards [Paper7PrimeRows.reduce ha 1,CollarSift.rows ha,CollarReciprocal.collar ha,
    UniformTransfer.absorb A,
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (1:ℝ))] with X h hr hc hx hh
  have hg := h CollarSift.K hr
  have hl : 0 < log X := by linarith [hx.2.1]
  have ht : 1 ≤ log (log X) := hh
  have hs := Paper7Series.positive X
  have hk : 0 ≤ CollarSift.K := by unfold CollarSift.K; positivity
  have hm : UniformTransfer.scale X 1 ≤ majorant X A := by
    rw [UniformTransfer.scale,rpow_one,majorant]
    have hp := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 4*A+30) ht
    have hu := one_le_mul_of_one_le_of_one_le hp hs
    apply le_trans (le_mul_of_one_le_left (by positivity) hu)
    exact le_of_eq (by ring)
  refine ⟨hg.1,hg.2.trans ?_⟩
  apply (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg hk (zero_le_one.trans hs))
      (Nat.cast_nonneg X)))).trans
  unfold majorant constant
  exact le_of_eq (by ring)

def cost := 2*C2*(258^3*exp 3)

theorem growth :
    ∀ᶠ X : ℕ in atTop, singular X ≤ cost*(log (log X))^3 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hv := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_nat_floor_atTop.comp ht))
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ)),
    hv.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop 0] with X hl hh hz hx
  have h : 1 ≤ log (log X) := hh
  apply (CollarGrowth.bound hx hl h hz).trans
  have hp : 0 ≤ 2*C2 := by linarith [Paper7Series.lower]
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(1+128*log (log X)))
    (by linarith : 2*(1+128*log (log X)) ≤ 258*log (log X)) 3
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (exp_pos 3).le) hp).trans
  exact le_of_eq (by unfold cost; ring)

theorem small {A D : ℝ} (ha : 0 < A) (hd : 0 < D) :
    (fun X : ℕ => D*majorant X A) =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε he
  let B := D*(4*A+30)*cost
  have hk : 0 < cost := by
    unfold cost
    have hc : 0 < C2 := by linarith [Paper7Series.lower]
    positivity
  have hb : 0 < B := by unfold B; positivity
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hs := ((isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ) < 1)).comp_tendsto ht).def
    (div_pos he hb)
  filter_upwards [growth,hs,ht.eventually (eventually_ge_atTop (1:ℝ))] with X hg h hl
  have hl' : 1 ≤ log X := hl
  have hl0 : 0 < log X := by linarith
  have hh := log_nonneg hl'
  have hp := zero_le_one.trans (Paper7Series.positive X)
  change ‖log (log X) ^ (4:ℝ)‖ ≤ ε/B * ‖(log X)^(1:ℝ)‖ at h
  rw [rpow_one,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_pos hl0] at h
  change ‖D*majorant X A‖ ≤ ε*‖(X:ℝ)‖
  rw [majorant,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (Nat.cast_nonneg X)]
  rw [← mul_assoc D]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg X)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) hd.le).trans
  have hb' := (div_le_iff₀ hl0).mpr (show B * (log (log X))^4 ≤ ε*log X by
    rw [div_mul_eq_mul_div] at h
    linarith only [(le_div_iff₀ hb).mp h])
  exact le_trans (le_of_eq (by unfold B; ring : D*((4*A+30)*log (log X)/log X*
    (cost*(log (log X))^3)) = B*(log (log X))^4/log X)) hb'

theorem decay {A : ℝ} (ha : 0 < A) :
    (fun X : ℕ => contribution X A) =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  have hd : 0 < constant := by unfold constant CollarSift.K; positivity
  apply Asymptotics.isLittleO_iff.mpr
  intro ε he
  filter_upwards [upper ha,(small ha hd).def he] with X hh ht
  apply le_trans _ ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2.trans (le_abs_self _)

theorem balanced_bound : ∃ D : ℝ, 0 < D ∧ ∀ A : ℝ, 0 < A →
    (∀ᶠ X : ℕ in atTop, 0 ≤ contribution X A ∧ contribution X A ≤ D*majorant X A) ∧
    (fun X : ℕ => majorant X A) =o[atTop] (fun X : ℕ => (X:ℝ)) ∧
    (fun X : ℕ => contribution X A) =o[atTop] (fun X : ℕ => (X:ℝ)) := by
  refine ⟨constant,by unfold constant CollarSift.K; positivity,fun A ha => ⟨upper ha,?_,decay ha⟩⟩
  simpa only [one_mul] using small ha (show (0:ℝ) < 1 by norm_num)

end

#print axioms upper
#print axioms growth
#print axioms small
#print axioms decay
#print axioms balanced_bound
end GoldbachZfcReduction.Paper7Collar
