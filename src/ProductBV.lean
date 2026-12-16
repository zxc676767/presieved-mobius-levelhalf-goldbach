import ProductPackets

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductBV
noncomputable section
open Filter Finset Real UniformTransfer WeightedPan PowerWindow ProductPackets
open ProductMoment RoughPrimitive CollarPower

theorem correction {X Q Y : ℕ} {b : ℝ} (hg : Good X Y)
    (hq : (Q:ℝ) ≤ √X/(log X)^(b+8)) :
    6*(log X)^2 * ((Q/Y:ℕ)*(6*dual X Y*(log X)^2)) ≤ 36*scale X b := by
  have hl : 1 ≤ log X := by linarith [hg.big]
  have hp : 0 < log X := by linarith
  have hy : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by linarith [hg.low])
  have hx : (0:ℝ) < X := by exact_mod_cast hg.pos
  have hs : √X ≤ (Y:ℝ)^2 := by
    rw [sqrt_eq_rpow,← log_le_log_iff (by positivity) (by positivity),log_rpow hx,log_pow]
    push_cast
    linarith [hg.wide]
  have hm : ((Q/Y:ℕ):ℝ)*(dual X Y:ℝ) ≤ scale X (b+8) := by
    have ha : ((Q/Y:ℕ):ℝ)*(Y:ℝ) ≤ Q := by exact_mod_cast Nat.div_mul_le_self Q Y
    have hv : (dual X Y:ℝ)*Y ≤ X := by
      exact_mod_cast (Nat.mul_le_mul_left (dual X Y) (Nat.le_succ Y)).trans (product_le X Y)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hy)
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by unfold scale; positivity : 0 ≤ scale X (b+8)))
    exact (le_of_eq (by ring : ((Q/Y:ℕ):ℝ)*(dual X Y:ℝ)*Y^2 =
      ((Q/Y:ℕ):ℝ)*Y*((dual X Y:ℝ)*Y))).trans ((mul_le_mul (ha.trans hq) hv
      (by positivity) (by positivity)).trans (le_of_eq (by unfold scale; ring)))
  have hr := BVMean.scale_add hp b 8
  rw [show (log X)^(8:ℝ) = (log X)^8 by norm_cast] at hr
  rw [← hr]
  have hv := mul_le_mul hm (pow_le_pow_right₀ hl (show 4 ≤ (8:ℕ) by decide))
    (by positivity) (by unfold scale; positivity)
  exact (le_of_eq (by ring : 6*(log X)^2 * ((Q/Y:ℕ)*(6*dual X Y*(log X)^2)) = 36 * (((Q/Y:ℕ):ℝ)*dual X Y*(log X)^4))).trans ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 36)).trans (le_of_eq (by ring)))

theorem total {X Q Y : ℕ} {b K : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (hl : 1 ≤ Real.log X) (hg : Good X Y)
    (hq : (Q:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+8))
    (hm : ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ Real.sqrt X/(Real.log X)^(b+3+5) →
      BVAbel.moment (select (mean X Y)) N ≤ K*scale X (b+3)*N) :
    (∑ q ∈ Icc 1 Q, budget X Y Q q) ≤ (18*K+36)*scale X b := by
  have hp : 0 < Real.log X := by linarith
  have hu : Q ≤ Nat.sqrt X := by
    have he := hq.trans (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hl (by linarith)))
    rw [Nat.le_sqrt]
    have h := mul_le_mul he he (by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
    exact_mod_cast h
  have hqX := hu.trans (Nat.sqrt_le_self _)
  have hM := BVAbel.partial_sum
    (show 0 ≤ K*scale X (b+3) by unfold scale; positivity) hqX hl (f:=select (mean X Y))
    (fun j hj => hm j (mem_Icc.mp hj).1 (by
      rw [show b+3+5=b+8 by ring]
      exact (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans hq))
  have hr := BVMean.scale_add hp b 3
  rw [show (Real.log X)^(3:ℝ) = (Real.log X)^3 by norm_cast] at hr
  apply (collect hl hqX Y).trans
  rw [mul_add,add_mul (18*K)]
  refine add_le_add ((mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_) (correction hg hq)
  rw [← hr]
  exact le_of_eq (by ring)

theorem uniform {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      ∀ Q : ℕ, (Q:ℝ) ≤ √X/(log X)^(b+8) →
      (∑ q ∈ Icc 1 Q, budget X (cut X ε) Q q) ≤ B*scale X b := by
  obtain ⟨K,hk,h⟩ := ProductMoment.uniform (s:=b+3) (by linarith)
  refine ⟨18*K+36,by positivity,?_⟩
  filter_upwards [h,absorb b,window] with X hm hx hw
  exact fun ε h0 h1 _ hq => total hb hk hx.2.1 (hw ε h0 h1).1 hq (hm ε h0 h1)

theorem progressions {b : ℝ} (hb : 0 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop, Even X → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/6 →
      let Y := cut X ε
      ∀ Q : ℕ, (Q:ℝ) ≤ √X/(log X)^(b+8) →
      (∑ q ∈ (Icc 1 Q).filter (fun q => Squarefree q ∧ Nat.Coprime q X),
        |ProductRows.batch X Y q - RoughLength.length X Y * (q.totient:ℝ)⁻¹|) ≤ B*scale X b := by
  obtain ⟨B,hb',hB⟩ := uniform hb
  refine ⟨B,hb',?_⟩
  filter_upwards [hB,window] with X h hw
  intro he ε h0 h1 Y Q hq
  have hg := (hw ε h0 h1).1
  have hl : 1 ≤ log X := by linarith [hg.big]
  have hu : Q ≤ X := by
    have hh := hq.trans (div_le_self (sqrt_nonneg _) (one_le_rpow hl (by linarith)))
    exact_mod_cast hh.trans ((Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg (α:=ℝ) X,
      le_self_pow₀ (show (1:ℝ) ≤ X by exact_mod_cast hg.pos) (by decide : (2:ℕ) ≠ 0)⟩) : √(X:ℝ) ≤ (X:ℝ))
  apply le_trans _ (h ε h0 h1 Q hq)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun q => Squarefree q ∧ Nat.Coprime q X) (Icc 1 Q)) (fun q _ _ => ProductPackets.pos X Y Q q))
  refine sum_le_sum fun q hh => ?_
  obtain ⟨hv,hs,hc⟩ := mem_filter.mp hh
  have ho := Nat.coprime_two_right.mp (hc.of_dvd_right (even_iff_two_dvd.mp he))
  simpa only [LevelHalf.localFactor,if_pos hc] using
    ProductPackets.single (mem_Icc.mp hv).1 (mem_Icc.mp hv).2 hu hl (by linarith [hg.low] : 0 < cut X ε) ⟨hs,ho⟩ hc

end

#print axioms correction
#print axioms total
#print axioms uniform
#print axioms progressions
end GoldbachZfcReduction.ProductBV
