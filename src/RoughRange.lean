import RoughModuli

set_option autoImplicit false
namespace GoldbachZfcReduction.RoughRange
noncomputable section
open Filter Finset Real UniformTransfer SquareScales QuarterRange BVCharacter
open ProgressionBridge PowerWindow RoughPrimitive

theorem budget {X Y : ℕ} {A B : ℝ} {F : ℕ → ℝ}
    (hl : 1 ≤ Real.log X) (hy : Y ≤ Nat.sqrt X)
    (hc : minorCost X ≤ scale X A) (hf : (∑ d ∈ Icc 2 Y, F d) ≤ B*scale X (A+1)) :
    cost X Y F ≤ (2*B+1)*scale X A := by
  have hp : 0 < Real.log X := by linarith
  have hs : (Y:ℝ) ≤ (Nat.sqrt X:ℝ) := by exact_mod_cast hy
  have hsmall : 2*(Y:ℝ)*(Real.log X)^2 ≤ scale X A := by
    apply le_trans _ hc
    unfold minorCost
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) Y]) (sq_nonneg _)
  have hmain := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2*Real.log X)
  have he : 2*Real.log X * (B * scale X (A+1)) = 2*B*scale X A := by
    unfold scale
    rw [Real.rpow_add hp,Real.rpow_one]
    field_simp [hp.ne',(Real.rpow_pos_of_pos hp A).ne']
    ring
  rw [he] at hmain
  rw [cost,add_mul,one_mul]
  exact add_le_add hmain hsmall

theorem effective {A : ℝ} (ha : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ D : ℕ,
      (D:ℝ) ≤ √N/(log N)^(A+1+8) →
      cost N D (select (family N)) ≤ K * scale N A := by
  obtain ⟨B,hb,hB⟩ := RoughModuli.uniform (b:=A+1) (by linarith)
  refine ⟨2*B+1,by positivity,?_⟩
  filter_upwards [hB,absorb A] with N h hn
  intro D hd
  have hu : D ≤ Nat.sqrt N := by
    have he := hd.trans (div_le_self (sqrt_nonneg _) (one_le_rpow hn.2.1 (by linarith)))
    rw [Nat.le_sqrt]
    have hh := mul_le_mul he he (by positivity) (sqrt_nonneg _)
    rw [mul_self_sqrt (Nat.cast_nonneg _)] at hh
    exact_mod_cast hh
  apply budget hn.2.1 hu hn.2.2
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl)
    (fun r _ _ => RoughMoment.nonnegative (family_nonneg N r))).trans (h D hd)

theorem sized {X Y N D : ℕ} {b : ℝ} (hb : 0 < b) (hg : Good X Y)
    (hm : (log X)^b ≤ root X (1/40)/2) (hd : (D:ℝ) ≤ root X (1/10))
    (hn : Y ≤ N) (hu : N ≤ X) : (D:ℝ) ≤ √N/(log N)^b := by
  have hx : (0:ℝ) < X := by exact_mod_cast hg.pos
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from hg.low.trans hn)
  have hl : 0 < log N := log_pos hn'
  have hp : 0 < (N:ℝ) := by linarith
  have hr : root X (1/8) ≤ √N := by
    have hv := hg.wide.trans (log_le_log (by exact_mod_cast (show 0 < Y by linarith [hg.low]))
      (by exact_mod_cast hn : (Y:ℝ) ≤ N))
    rw [root,sqrt_eq_rpow,← log_le_log_iff (by positivity) (by positivity),
      log_rpow hx,log_rpow hp]
    linarith
  rw [le_div_iff₀ (by positivity)]
  have hs := (rpow_le_rpow hl.le (log_le_log hp (by exact_mod_cast hu : (N:ℝ) ≤ X)) hb.le).trans hm
  apply (mul_le_mul hd (hs.trans (by unfold root; exact half_le_self (by positivity)))
    (by positivity) (by unfold root; positivity)).trans
  change root X (1/10) * root X (1/40) ≤ √N
  unfold root
  rw [← rpow_add hx,show (1:ℝ)/10+1/40=1/8 by norm_num]
  exact hr

theorem exists_cut :
    ∀ᶠ X : ℕ in atTop, (start X:ℝ) ≤ root X (1/10) := by
  filter_upwards [eventually_ge_atTop 1, margin 0 (1/60) (by norm_num)] with X hx hm
  rw [rpow_zero] at hm
  have hp : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hh : (1:ℝ) ≤ root X (1/12) := one_le_rpow hp (by norm_num)
  rw [start,Nat.cast_add,Nat.cast_one]
  have hr : root X (1/10) = root X (1/12)*root X (1/60) := by
    rw [root,root,root,← rpow_add (by positivity)]; norm_num
  rw [hr]
  have ht := Nat.floor_le (by linarith : 0 ≤ root X (1/12))
  nlinarith only [hh,ht,hm]

theorem means {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ D : ℕ, start X ≤ D → D ≤ X →
      FullMean X D (Paper7Series.singular X) A C := by
  obtain ⟨C,hc,hC⟩ := Paper7Ordinary.means PerronDecay.ordinary_decay ha
  obtain ⟨J,hj,hJ⟩ := AnchorUniform.normalized PerronDecay.ordinary_decay ha
  refine ⟨2*C+J,by positivity,?_⟩
  filter_upwards [hC,hJ,ranges ha,eventually_ge_atTop 1] with X h hj' hr hx
  intro he D hd hu
  have hp := (CommonInputs.reduced hx hr.2.2.1 hr.1 hc h).1
  exact EndpointMeans.identify (EndpointMeans.full hr.1 hd hu hp) (hj' he)

end

#print axioms budget
#print axioms effective
#print axioms sized
#print axioms exists_cut
#print axioms means
end GoldbachZfcReduction.RoughRange
