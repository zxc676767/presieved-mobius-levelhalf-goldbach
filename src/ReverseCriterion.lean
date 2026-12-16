import ReverseScalar

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseCriterion
noncomputable section
open Finset Real Filter ReverseScalar ReversePoint Paper7Cut ReverseCycle ReverseModel RoughShort
open SplitScale SplitGap CollarPower Paper7Point Asymptotics RoughLevels UniformTransfer
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def correction (X : ℕ) := factor X (limit X 1) (K X)
def resolved (X : ℕ) (ε : ℝ) := residue X (cut X ε) (pivot X) (edge X) (limit X 1) (K X)

def density (X a d : ℕ) : ℝ :=
  if a.gcd d ∣ X then ↑(a.gcd d) / ((a:ℝ)*d) else 0
def joint (X U D : ℕ) := ∑ a ∈ Icc 2 U, ∑ d ∈ Icc 2 D, weight a * weight d * density X a d

theorem ratio_eq {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (X : ℕ) :
    (a:ℝ)⁻¹ * ratio X a d = density X a d := by
  simp only [ratio,density,Nat.gcd_comm d a]
  split
  · have ht : 0 < d/(a.gcd d) :=
      Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) (by rw [Nat.gcd_comm a d]; exact Nat.gcd_pos_of_pos_left a hd)
    have hh : (↑(d/(a.gcd d)):ℝ)*(a.gcd d) = d := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a d)
    rw [eq_div_iff (by positivity : (a:ℝ)*d ≠ 0)]
    calc
      _ = (↑(d/(a.gcd d)):ℝ)⁻¹ * d := by rw [mul_mul_mul_comm,inv_mul_cancel₀ (by positivity : (a:ℝ) ≠ 0),one_mul]
      _ = _ := by rw [← hh,inv_mul_cancel_left₀ (by positivity)]
  rw [mul_zero]

theorem split (X D U : ℕ) : factor X D U = baseline X U - joint X U D := by
  rw [factor,baseline,joint,← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  have hp : 0 < a := by linarith [(mem_Icc.mp ha).1]
  rw [bias,mul_sub,avg,mul_sum]
  congr 1
  · rw [mul_assoc,inv_mul_cancel_left₀ (by positivity : (a:ℝ) ≠ 0)]
  refine sum_congr rfl fun d hd => ?_
  rw [← ratio_eq hp (by linarith [(mem_Icc.mp hd).1] : 0 < d)]
  ring

theorem symmetry (X U D : ℕ) : joint X U D = joint X D U := by
  rw [joint,joint,sum_comm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun a ha => ?_
  rw [mul_comm (weight a),density,density,Nat.gcd_comm a d,mul_comm (a:ℝ)]

theorem uniform {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      |SplitPoint.longSum X ε - resolved X ε| ≤ C * scale X A := by
  obtain ⟨C,hc,hC⟩ := ReversePoint.uniform ha
  refine ⟨C+28,by positivity,?_⟩
  filter_upwards [hC,ReverseScalar.uniform A] with X h hv
  intro he ε h0 h1
  rw [resolved,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h he ε h0 h1) (hv ε h0 h1))

theorem moving {u : ℕ → ℝ} (hu : ∀ᶠ X : ℕ in atTop, 0 ≤ u X ∧ u X ≤ 1/6) :
    (fun X => ProductPoint.remainder 1 X (u X) - resolved X (u X))
      =o[evens] (fun X => (X:ℝ)) := by
  obtain ⟨C,hc,hC⟩ := uniform (A:=1) (by norm_num)
  have hh : (fun X => SplitPoint.longSum X (u X) - resolved X (u X)) =o[evens] (fun X => (X:ℝ)) := by
    apply isLittleO_iff.mpr
    intro c hc'
    rw [evens,Filter.eventually_inf_principal]
    filter_upwards [hC,hu,absorb 1,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (C/c))] with X h ha ht hl
    intro hx
    have hp : 0 < log X := by linarith [ht.2.1]
    have hl' : C/c ≤ log X := hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast]
    apply (h hx _ ha.1 ha.2).trans
    rw [scale,rpow_one,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc').mp hl') (Nat.cast_nonneg (α:=ℝ) X)]
  simpa only [Pi.add_apply,sub_add_sub_cancel] using (SplitPoint.negligible hu).add hh

theorem criterion {δ : ℝ} (hd : δ ≤ 1/6) :
    Paper7PowerMain.cubicLaw value 4 δ ↔ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (fun X => resolved X ε) =o[evens] (fun X => (X:ℝ)) := by
  rw [ProductPoint.criterion (by norm_num : (0:ℝ) < 1) hd]
  refine forall_congr' fun ε => forall_congr' fun h0 => forall_congr' fun h1 => ?_
  have hv := moving (u:=fun _ => ε) (Eventually.of_forall fun _ => ⟨h0.le,h1.trans hd⟩)
  unfold ProductPoint.cancellation
  constructor
  · intro h
    simpa only [Pi.sub_apply,sub_sub_cancel] using h.sub hv
  intro h
  simpa only [Pi.add_apply,sub_add_cancel] using hv.add h

end

#print axioms ratio_eq
#print axioms split
#print axioms symmetry
#print axioms uniform
#print axioms moving
#print axioms criterion
end GoldbachZfcReduction.ReverseCriterion
