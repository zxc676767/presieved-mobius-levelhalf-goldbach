import Paper7PartI

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Dual
noncomputable section
open Filter WeightedPan SquareScales UniformTransfer

def size (X : ℕ) (A : ℝ) := Real.sqrt X*(Real.log X)^(4*A+30)

theorem rounding {X : ℕ} {c D : ℝ} (h2 : 2 ≤ c) (hc : c ≤ D) (hs : D*c = X) :
    1-4/c ≤ (dual X ⌊c⌋₊:ℝ)/D ∧ (dual X ⌊c⌋₊:ℝ)/D ≤ 1 := by
  have cp : 0 < c := by linarith
  have dp : 0 < D := cp.trans_le hc
  let E := dual X ⌊c⌋₊
  have hu : (E:ℝ)*(⌊c⌋₊+1:ℝ) ≤ X := by
    exact_mod_cast ((Nat.div_mul_le_self (X-2) (⌊c⌋₊+1)).trans (Nat.sub_le _ _))
  have he : (E:ℝ) ≤ D := by
    apply le_of_mul_le_mul_right _ cp
    rw [hs]
    exact (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one c).le (Nat.cast_nonneg _)).trans hu
  refine ⟨(le_div_iff₀ dp).mpr ?_,(div_le_one dp).mpr he⟩
  have hn : X < (E+1)*(⌊c⌋₊+1)+2 := by
    have ht : X-2 < (E+1)*(⌊c⌋₊+1) := by
      by_contra! bad
      have hd : E+1 ≤ E := (Nat.le_div_iff_mul_le (by omega : 0 < ⌊c⌋₊+1)).mpr bad
      omega
    omega
  have ht : (X:ℝ) < ((E:ℝ)+1)*(⌊c⌋₊+1:ℝ)+2 := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left (Nat.floor_le cp.le) (1:ℝ))
    (by positivity : 0 ≤ (E:ℝ)+1)
  apply le_of_mul_le_mul_right _ cp
  rw [show (1-4/c)*D*c = D*c-4*D by field_simp; ring]
  linarith

theorem location {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ cap X A ∧ cap X A ≤ size X A ∧ size X A * cap X A = X := by
  filter_upwards [QuarterRange.range ha,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (3:ℝ))] with X hx hu
  have hh : (3:ℝ) ≤ root X (1/3) := hu
  have hv : 2 < cap X A := lt_of_lt_of_le (by linarith : 2 < root X (1/3)) hx.2.2.2.2.1
  have hb := Real.one_le_rpow hx.2.1 (by linarith : 0 ≤ 4*A+30)
  have hp : 0 < (Real.log X)^(4*A+30) := by linarith
  refine ⟨hv.le,?_⟩
  unfold cap at hv ⊢
  rw [max_eq_right ((lt_max_iff.mp hv).resolve_left (lt_irrefl _)).le]
  unfold size
  constructor
  · exact (div_le_self (Real.sqrt_nonneg _) hb).trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hb)
  · rw [mul_comm (Real.sqrt X),mul_assoc,← mul_div_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp

theorem ratio {A : ℝ} (ha : 0 < A) :
    Tendsto (fun X : ℕ => (dual X ⌊cap X A⌋₊:ℝ)/size X A) atTop (nhds 1) := by
  have hh : Tendsto (fun X : ℕ => cap X A) atTop atTop :=
    tendsto_atTop_mono' atTop ((QuarterRange.range ha).mono fun X hx => hx.2.2.2.2.1)
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop)
  have hu := (location ha).mono fun X h => rounding h.1 h.2.1 h.2.2
  have hl : Tendsto (fun X : ℕ => 1-4/cap X A) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub
      (hh.const_div_atTop (4:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hu.mono fun _ h => h.1) (hu.mono fun _ h => h.2)

theorem order {A : ℝ} (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, size X A / 2 ≤ (dual X ⌊cap X A⌋₊:ℝ) ∧
      (dual X ⌊cap X A⌋₊:ℝ) ≤ size X A := by
  filter_upwards [location ha, (ratio ha).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with X hx hr
  have hp : 0 < size X A := by linarith [hx.1,hx.2.1]
  exact ⟨by linarith [(lt_div_iff₀ hp).mp hr], (div_le_one hp).mp (rounding hx.1 hx.2.1 hx.2.2).2⟩

end

#print axioms rounding
#print axioms location
#print axioms ratio
#print axioms order
end GoldbachZfcReduction.Paper7Dual
