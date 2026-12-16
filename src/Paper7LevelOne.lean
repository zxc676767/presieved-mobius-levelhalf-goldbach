import SiegelFunctions

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelCost
noncomputable section
open Filter Metric DirichletCharacter Paper7Siegel SiegelSign SiegelAbel SiegelProducts
open scoped Topology

variable {ε C B d : ℝ} {k : ℕ}

theorem pick (he : 0 < ε) : ∃ k : ℕ, k ≠ 0 ∧ 2 ≤ ε/2*k ∧
    ∃ d : ℝ, 0 < d ∧ (1+2*d)^(k+1) ≤ 3/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have h0 : (0:ℝ) < k := lt_trans (by positivity) hk
  rw [div_lt_iff₀ he] at hk
  refine ⟨k,by exact_mod_cast h0.ne',by linarith,?_⟩
  have ht : Continuous (fun x : ℝ => (1+2*x)^(k+1)) := by fun_prop
  have hs : ∀ᶠ x : ℝ in 𝓝[>] 0, (1+2*x)^(k+1) < 3/2 :=
    (show Tendsto (fun x : ℝ => (1+2*x)^(k+1)) (𝓝[>] 0) (𝓝 ((1+2*(0:ℝ))^(k+1))) from ht.continuousWithinAt).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨x,hx,hx'⟩ := (hs.and self_mem_nhdsWithin).exists
  exact ⟨x,hx',hx.le⟩

theorem constants (hd : 0 < d) (hk : k ≠ 0) (B C : ℝ) :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ A ≤ 1/4 ∧ A ≤ d/4 ∧
      A ≤ (1-(1+d)/(1+2*d))/4 ∧ (B*D)^k*C ≤ A^(k+1) := by
  let A := min (min (1/4) (d/4)) ((1-(1+d)/(1+2*d))/4)
  have hr : (1+d)/(1+2*d) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have ha : 0 < A := by
    have := sub_pos.mpr hr
    unfold A
    positivity
  have ht : Continuous (fun x : ℝ => (B*x)^k*C) := by fun_prop
  have hs : ∀ᶠ x : ℝ in 𝓝[>] 0, (B*x)^k*C < A^(k+1) :=
    (show Tendsto (fun x : ℝ => (B*x)^k*C) (𝓝[>] 0) (𝓝 ((B*0)^k*C)) from ht.continuousWithinAt).eventually
      (gt_mem_nhds (by simp [zero_pow hk]; positivity))
  obtain ⟨D,hD,hD'⟩ := (hs.and self_mem_nhdsWithin).exists
  exact ⟨D,A,hD',ha,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _,hD.le⟩

theorem scale {t D a v : ℝ} (ht : 1 ≤ t) (hb : 0 ≤ B) (hc : 1 ≤ C)
    (_hd : 0 < D) (ha : 0 ≤ a) (hv : v < D/t^ε) (hg : a ≤ B*t^(ε/2)*v)
    (hw : 2 ≤ ε/2*k) : a^k * (C*t^2) ≤ (B*D)^k*C := by
  have hp : 0 < t := by linarith
  have hc0 : 0 < C := by linarith
  have h1 : a*t^(ε/2) ≤ B*D := by
    refine (mul_le_mul_of_nonneg_right (hg.trans
      (mul_le_mul_of_nonneg_left hv.le (by positivity))) (by positivity)).trans_eq ?_
    rw [show t^ε = t^(ε/2)*t^(ε/2) by rw [← Real.rpow_add hp,show ε/2+ε/2=ε by ring]]
    field_simp
    ring
  have h2 : t^2 ≤ (t^(ε/2))^k := by
    rw [← Real.rpow_natCast (t^(ε/2)),← Real.rpow_mul hp.le,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le ht hw
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 k) hc0.le
  rw [mul_pow] at h3
  rw [mul_comm C,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (pow_nonneg ha k)) hc0.le).trans h3

theorem force (he : 2 ≤ ε/2*k) (hk : k ≠ 0) (hd : 0 < d) (hw : (1+2*d)^(k+1) ≤ 3/2)
    (hb : 0 ≤ B) (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ t v : ℝ, 1 ≤ t → v < D/t^ε →
      ∀ G a, Positive G a → ‖G 1‖ ≤ B*t^(ε/2)*v →
        (∀ z ∈ sphere (2:ℂ) (3/2), ‖dslope G 1 z‖ ≤ C*t^2) →
        (G ((1-d:ℝ):ℂ)).re < 0 := by
  obtain ⟨D,A,hD,hA,h1,h2,h3,h4⟩ := constants hd hk B C
  refine ⟨D,hD,?_⟩
  intro t v ht hv G a h hg hM
  have hm : 1 ≤ C*t^2 := hc.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  exact neg h hk hd hA h1 h2 h3 hw hm hM
    ((scale ht hb hc hD (norm_nonneg _) hv hg he).trans h4)

theorem fixed (q : ℕ) [NeZero q] (ε : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ χ : DirichletCharacter ℂ q,
      Target χ → D/(q:ℝ)^ε ≤ ‖LFunction χ 1‖ := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hh : ∀ᶠ D : ℝ in 𝓝[>] 0, ∀ χ : DirichletCharacter ℂ q,
      Target χ → D/(q:ℝ)^ε ≤ ‖LFunction χ 1‖ := by
    refine (eventually_all).mpr fun χ => ?_
    by_cases hχ : Target χ
    · have hn := norm_pos_iff.mpr (LFunction_apply_one_ne_zero (ne_one χ hχ))
      have hp : 0 < ‖LFunction χ 1‖*(q:ℝ)^ε := by positivity
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with D hD
      exact fun _ => (div_le_iff₀ (by positivity)).mpr (le_of_lt hD)
    exact Eventually.of_forall fun _ h => (hχ h).elim
  obtain ⟨D,hD,hD'⟩ := (hh.and self_mem_nhdsWithin).exists
  exact ⟨D,hD',hD⟩

end

#print axioms pick
#print axioms constants
#print axioms scale
#print axioms force
#print axioms fixed
end GoldbachZfcReduction.SiegelCost

set_option autoImplicit false
namespace GoldbachZfcReduction.SiegelEnd
noncomputable section
open DirichletCharacter Paper7Siegel SiegelSign SiegelAbel SiegelProducts SiegelCost

variable {q r : ℕ} [NeZero q] [NeZero r] {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
  {ε d : ℝ} {k : ℕ}

theorem cross (hc : Target χ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, ∀ [NeZero r], ∀ ψ : DirichletCharacter ℂ r,
      Target ψ → q ≠ r → ‖doubleL χ ψ 1‖ ≤ B*(r:ℝ)^(ε/2)*‖LFunction ψ 1‖ := by
  have h1 := Real.log_natCast_nonneg q
  have h2 : 0 < ε/2 := by positivity
  refine ⟨‖LFunction χ 1‖*(25+3*Real.log q+3/(ε/2)),by positivity,?_⟩
  intro r _ ψ hp hn
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hx : ‖LFunction (mix χ ψ) 1‖ ≤ (25+3*Real.log q+3/(ε/2))*(r:ℝ)^(ε/2) := by
    refine (at_one _ (mix_ne χ ψ hc hp hn)).trans ?_
    rw [Nat.cast_mul,Real.log_mul hq.ne' hr.ne']
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 25+3*Real.log q)
      (Real.one_le_rpow hr1 h2.le)
    have h4 := Real.log_le_rpow_div hr.le h2
    rw [div_eq_mul_inv] at h4
    rw [div_eq_mul_inv]
    linarith only [h3,h4]
  rw [doubleL,SiegelProducts.one,norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    (norm_nonneg _)).trans_eq (by ring)

theorem find_zero (hc : Target χ) (hd : 0 < d)
    (hs : (single χ ((1-d:ℝ):ℂ)).re < 0) :
    ∃ u : ℝ, 0 < u ∧ u ≤ d ∧ single χ ((1-u:ℝ):ℂ) = 0 := by
  let f := fun x : ℝ => (single χ ((1-x:ℝ):ℂ)).re
  have h := good χ hc
  have h1 : 0 ≤ (single χ 1).re := (Complex.nonneg_iff.mp (residue h)).1
  have h0 : 0 ≤ f 0 := by simpa [f] using h1
  have hf : Continuous f :=
    Complex.continuous_re.comp (h.entire.continuous.comp (by fun_prop : Continuous
      (fun x : ℝ => ((1-x:ℝ):ℂ))))
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hd.le hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f d) (f 0) from ⟨hs.le,h0⟩)
  have hz : single χ ((1-u:ℝ):ℂ) = 0 :=
    Complex.ext he (real_axis h (1-u))
  refine ⟨u,hu.1.lt_of_ne ?_,hu.2,hz⟩
  intro he'
  apply LFunction_apply_one_ne_zero (SiegelAbel.ne_one χ hc)
  simpa only [← he',sub_zero,Complex.ofReal_one,SiegelProducts.one] using hz

theorem with_zero (hc : Target χ) (he : 0 < ε) (hk : k ≠ 0) (hs : 2 ≤ ε/2*k)
    (hd : 0 < d) (hw : (1+2*d)^(k+1) ≤ 3/2)
    (hz : single χ ((1-d:ℝ):ℂ) = 0) : Lower ε := by
  obtain ⟨B,hb,hB⟩ := cross hc he
  obtain ⟨C,hc',hC⟩ := growth_pair χ hc
  obtain ⟨D,hD,h⟩ := force hs hk hd hw hb hc'
  obtain ⟨E,hE,hfixed⟩ := fixed q ε
  refine ⟨min D E,lt_min hD hE,?_⟩
  intro r _ ψ hp
  rcases eq_or_ne q r with hq|hq
  · subst r
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hfixed ψ hp)
  refine (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
  by_contra! hbad
  have hu := h r _ (by exact_mod_cast NeZero.pos r) hbad _ _ (good_pair χ ψ hc hp hq)
    (hB r ψ hp hq) (hC r ψ hp hq)
  rw [doubleL,hz,zero_mul,Complex.zero_re] at hu
  exact lt_irrefl _ hu

/-- The exceptional conductor is fixed before the uniform constant is chosen.
The argument is ineffective and does not assume that exceptional zeros are absent. -/
theorem lower : Siegel := by
  intro ε he
  obtain ⟨k,hk,hs,d,hd,hw⟩ := pick he
  obtain ⟨C,hc,hC⟩ := growth_single
  obtain ⟨D,hD,h⟩ := force hs hk hd hw (show (0:ℝ) ≤ 1 by norm_num) hc
  by_contra bad
  apply bad
  refine ⟨D,hD,?_⟩
  intro q _ χ hp
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  by_contra! hbad
  have hu := h q _ hq hbad _ _ (good χ hp) (by
    rw [SiegelProducts.one,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hq (by positivity))) (hC q χ hp)
  obtain ⟨u,hu0,hu',hz⟩ := find_zero hp hd hu
  have hw' : (1+2*u)^(k+1) ≤ 3/2 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) (k+1)).trans hw
  exact bad (with_zero hp he hk hs hu0 hw' hz)

theorem restricted : Paper7OddSW.Restricted := Paper7Siegel.control lower

theorem control {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    OddReverse.Control b c := restricted b c hb hc

theorem static {A : ℝ} (ha : 0 < A) : OddReverse.Static A :=
  Paper7OddSW.equivalence.mpr restricted A ha

theorem four (k : Paper7Criterion.Quantity) (A : ℝ) (ha : 0 < A) :
    Paper7Criterion.Uniform A k := (Paper7OddSW.four k).mpr restricted A ha

theorem theorem11i : Paper7OddSW.Both := Paper7OddSW.both_iff.mpr restricted

end

#print axioms cross
#print axioms find_zero
#print axioms with_zero
#print axioms lower
#print axioms restricted
#print axioms control
#print axioms static
#print axioms four
#print axioms theorem11i
end GoldbachZfcReduction.SiegelEnd
