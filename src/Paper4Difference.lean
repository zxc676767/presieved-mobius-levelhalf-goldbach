import Paper4Window
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Support

set_option autoImplicit false
namespace GoldbachZfcReduction.Paper4Difference
noncomputable section
open Finset Real MeasureTheory PairDeletion ReflectionWave Paper4Period
open Filter
open scoped ComplexConjugate

/-- Forward differences in the physical coordinate, before sampling. -/
def delta (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => fun x => delta h f k (x+h) - delta h f k x

theorem derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (delta h f k) (delta h (deriv f) k x) x := by
  induction k generalizing x with
  | zero => exact (hf x).hasDerivAt
  | succ k ih =>
    exact ((ih (x+h)).comp_add_const x h).sub (ih x)

theorem difference_bound {h B : ℝ} (hh : 0 ≤ h) {k : ℕ} {f : ℝ → ℝ}
    (hf : ∀ j < k, Differentiable ℝ (iteratedDeriv j f))
    (hb : ∀ x, ‖iteratedDeriv k f x‖ ≤ B) (x : ℝ) :
    ‖delta h f k x‖ ≤ B*h^k := by
  induction k generalizing f x with
  | zero => simpa [delta] using hb x
  | succ k ih =>
    have hd : Differentiable ℝ f := by simpa using hf 0 (Nat.succ_pos k)
    have hw : ∀ j < k, Differentiable ℝ (iteratedDeriv j (deriv f)) := by
      intro j hj
      rw [← iteratedDeriv_succ']
      exact hf (j+1) (Nat.succ_lt_succ hj)
    rw [iteratedDeriv_succ'] at hb
    have he : ∀ z, ‖deriv (delta h f k) z‖ ≤ B*h^k := by
      intro z
      rw [(derivative hd h k z).deriv]
      exact ih hw hb z
    have ht := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (derivative hd h k z).differentiableAt)
      (fun z _ => he z) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ x) (Set.mem_univ (x+h))
    rw [add_sub_cancel_left,Real.norm_of_nonneg hh,mul_assoc,← pow_succ] at ht
    exact ht

theorem zero_of_span {h : ℝ} (f : ℝ → ℝ) (x : ℝ) (k : ℕ)
    (hs : ∀ j : ℕ, j ≤ k → f (x+j*h) = 0) :
    delta h f k x = 0 := by
  induction k generalizing x with
  | zero => simpa [delta] using hs 0 le_rfl
  | succ k ih =>
    have hl := ih x (fun j hj => hs j (Nat.le_succ_of_le hj))
    have hr : delta h f k (x+h) = 0 := by
      apply ih
      intro j hj
      rw [show x+h+j*h = x+((j+1:ℕ):ℝ)*h by push_cast; ring]
      exact hs (j+1) (Nat.succ_le_succ hj)
    simp only [delta,hl,hr,sub_zero]

theorem compact {f : ℝ → ℝ} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

theorem chord_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/2) : 4*t ≤ ‖phase t - 1‖ := by
  let x : ℝ := π/2 * (2*t)
  let z := Complex.exp (x*Complex.I)
  have hu : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  have hq : z * conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; simp
  have hz : phase t = z*z := by
    unfold z x phase
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hi : 2*t ≤ sin x := Real.le_sin_mul (by positivity) (by linarith)
  rw [hz,show z*z-1 = z*(z-conj z) by rw [mul_sub,hq],norm_mul,hu,one_mul]
  refine le_trans ?_ (Complex.im_le_abs (z-conj z))
  rw [Complex.sub_im,Complex.conj_im,show z.im = sin x from Complex.exp_ofReal_mul_I_im x]
  linarith

theorem chord {t : ℝ} (ht : |t| ≤ 1/2) : 4*|t| ≤ ‖1 - phase t‖ := by
  rw [norm_sub_rev]
  have hh := chord_pos (abs_nonneg t) ht
  rcases le_total 0 t with h|h
  · simpa only [abs_of_nonneg h] using hh
  · rw [abs_of_nonpos h] at hh ⊢
    rw [← ReflectionWave.neg,← map_one (starRingEnd ℂ),← map_sub,RCLike.norm_conj] at hh
    exact hh

def sample (N : ℕ) (f : ℝ → ℝ) (n : ℕ) := f (n/N)

def packet (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ n ∈ range (2*N), (sample N f n:ℂ)*phase (n*t)

theorem packet_eq (N : ℕ) {f : ℝ → ℝ} (hz : f 0 = 0) (t : ℝ) :
    packet N f t = wave (2*N) (sample N f) t := by
  symm
  apply sum_subset (fun n h => mem_range.mpr (inside.mp h).2)
  intro n hn he
  rw [inside] at he
  rw [mem_range] at hn
  have : n = 0 := by omega
  simp [sample,this,hz]

theorem shift {N : ℕ} (hn : 0 < N) (g : ℝ → ℝ) (t : ℝ)
    (h0 : g 0 = 0) (h2 : g 2 = 0) :
    phase t * packet N (fun x => g (x+1/N) - g x) t =
      (1-phase t) * packet N g t := by
  let F := fun n : ℕ => (sample N g n:ℂ)*phase (n*t)
  have he : F (2*N) = 0 := by
    have hn' : (N:ℝ) ≠ 0 := by positivity
    have h : ((2*N:ℕ):ℝ)/N = 2 := by push_cast; field_simp
    simp only [F,sample,h,h2,Complex.ofReal_zero,zero_mul]
  have hz : F 0 = 0 := by simp [F,sample,h0]
  have hi : (∑ n ∈ range (2*N), F (n+1)) = packet N g t := by
    have h := (sum_range_succ' F (2*N)).symm.trans (sum_range_succ F (2*N))
    rw [he,hz,add_zero,add_zero] at h
    exact h
  rw [sub_mul,one_mul]
  conv_rhs => lhs; rw [← hi]
  simp only [packet,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  have ha : ((n+1:ℕ):ℝ)/N = n/N+1/N := by push_cast; ring
  have hb : phase (((n+1:ℕ):ℝ)*t) = phase (n*t)*phase t := by
    rw [ReflectionWave.add]; push_cast; ring_nf
  simp only [F,sample,ha,hb,Complex.ofReal_sub]
  ring

theorem edges {N k : ℕ} (hn : 16 ≤ N) (hk : k ≤ 3) {f : ℝ → ℝ}
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    delta (1/N) f k 0 = 0 ∧ delta (1/N) f k 2 = 0 := by
  have hx : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  constructor
  · apply zero_of_span
    intro j hj
    by_contra h
    have he := (hs h).1
    have hq : (j:ℝ) ≤ 3 := by exact_mod_cast hj.trans hk
    rw [zero_add,← mul_div_assoc,mul_one,le_div_iff₀ hp] at he
    linarith
  · apply zero_of_span
    intro j _
    by_contra h
    have he := (hs h).2
    have : 0 ≤ (j:ℝ)*(1/N) := by positivity
    linarith

theorem multiplier {N k : ℕ} (hn : 16 ≤ N) (hk : k ≤ 4) {f : ℝ → ℝ}
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) (t : ℝ) :
    ‖packet N (delta (1/N) f k) t‖ =
      ‖1 - phase t‖^k * ‖wave (2*N) (sample N f) t‖ := by
  induction k with
  | zero =>
    have hz : f 0 = 0 := by
      by_contra h
      have := (hs h).1
      norm_num at this
    rw [pow_zero,one_mul,delta,packet_eq N hz]
  | succ k ih =>
    obtain ⟨hl,hu⟩ := edges (k:=k) hn (by omega) hs
    have he := congrArg (fun z : ℂ => ‖z‖) (shift (N:=N) (by omega) _ t hl hu)
    simp only [norm_mul,modulus,one_mul] at he
    rw [ih (by omega),← mul_assoc,← pow_succ'] at he
    exact he

theorem decay {N : ℕ} (hn : 16 ≤ N) {f : ℝ → ℝ}
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hf : ContDiff ℝ 4 f) {B : ℝ} (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B)
    {t : ℝ} (h0 : 0 < |t|) (hu : |t| ≤ 1/2) :
    ‖wave (2*N) (sample N f) t‖ ≤ (B/(128*(N:ℝ)^3))/|t|^4 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hd : ∀ j < 4, Differentiable ℝ (iteratedDeriv j f) := by
    intro j hj
    exact hf.differentiable_iteratedDeriv _ (by exact_mod_cast hj)
  have he : ‖packet N (delta (1/N) f 4) t‖ ≤ 2*(N:ℝ)*(B*(1/(N:ℝ))^4) := by
    unfold packet
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (B*(1/(N:ℝ))^4) ?_).trans ?_)
    · intro n _
      rw [norm_mul,modulus,mul_one,Complex.norm_real]
      exact difference_bound (by positivity) hd hb _
    · rw [card_range,nsmul_eq_mul]; push_cast; exact le_rfl
  rw [multiplier hn le_rfl hs] at he
  have hh := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (chord hu) 4)
    (norm_nonneg (wave (2*N) (sample N f) t))).trans he
  apply le_of_mul_le_mul_left _ (show 0 < (4*|t|)^4 by positivity)
  exact hh.trans (by apply le_of_eq; field_simp; ring)

def profile (f : ℝ → ℝ) (u : ℝ) := f u * f (2-u)

def width (N : ℕ) (A : ℝ) := (log N)^A / (8*(N:ℝ))

def localized (N : ℕ) (A : ℝ) (f η : ℝ → ℝ) :=
  ∫ t in -width N A..width N A, (η (t/width N A):ℂ) * main (2*N) (sample N f) t

theorem profile_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 4 (profile f) := by
  exact hf.mul (hf.comp (contDiff_const.sub contDiff_id))

theorem profile_int {f : ℝ → ℝ} (hs : Function.support f ⊆ Set.Icc (1/3) (5/3)) :
    (∫ u in (0:ℝ)..2, profile f u) = ∫ u : ℝ, f u * f (2-u) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x h
  have he : f x = 0 := by
    by_contra hh
    have h1 := hs hh
    exact h ⟨by linarith [h1.1],by linarith [h1.2]⟩
  simp [profile,he]

theorem match_sample {N : ℕ} (hn : 0 < N) (f : ℝ → ℝ) (n : ℕ) (hn' : n ∈ domain (2*N)) :
    sample N f n * sample N f (2*N-n) = profile f (n/N) := by
  have hp : (N:ℝ) ≠ 0 := by positivity
  have he : ((2*N-n:ℕ):ℝ)/N = 2 - n/N := by
    rw [Nat.cast_sub (inside.mp hn').2.le]
    push_cast
    field_simp
  rw [sample,sample,profile,he]

theorem eta_bound {η : ℝ → ℝ} (hc : Continuous η) (hs : ∀ t, 1 ≤ |t| → η t = 0) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ t, |η t-1| ≤ J := by
  have hk : HasCompactSupport η := by
    refine HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc (-1) 1) isCompact_Icc ?_
    intro x hx
    by_contra hh
    exact hx (hs x (le_of_not_ge (fun h => hh (abs_le.mp h))))
  obtain ⟨J,hJ⟩ := hk.exists_bound_of_continuous hc
  have h : 0 ≤ J := (norm_nonneg _).trans (hJ 0)
  refine ⟨J+1,by positivity,fun t => (abs_sub _ _).trans ?_⟩
  rw [abs_one,← Real.norm_eq_abs]
  exact add_le_add (hJ t) le_rfl

theorem local_main {N : ℕ} (hn : 16 ≤ N) {f η : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    {B C : ℝ} (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ B) (hg : ∀ x, ‖deriv (profile f) x‖ ≤ C)
    (hc : Continuous η) (hz : ∀ t, |t| ≤ 1/2 → η t = 1) (he : ∀ t, 1 ≤ |t| → η t = 0)
    {J : ℝ} (ha : ∀ t, |η t - 1| ≤ J)
    {D : ℝ} (hd : 0 < D) (hu : D ≤ 1/2) :
    ‖(∫ t in -D..D, (η (t/D):ℂ)*main (2*N) (sample N f) t) -
      ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤
      2*(J*(B/(128*(N:ℝ)^3))^2/(7*(D/2)^7)) + 2*C := by
  have hg0 : profile f 0 = 0 := by
    have h : f 0 = 0 := by
      by_contra hh
      have := (hs hh).1
      norm_num at this
    simp [profile,h]
  have hp : 0 < N := by omega
  rw [← profile_int hs]
  refine Paper4Window.corrected ((profile_smooth hf).differentiable (by norm_num)) hg0
    ((norm_nonneg _).trans (hg 0)) hg hp _ (match_sample hp f)
    (by positivity) (by linarith) hu (fun t => η (t/D))
    (hc.comp (continuous_id.div_const D)) ?_ ?_ (fun t => ha _) ?_
  · intro t ht
    apply hz
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith
  · intro t ht
    apply he
    rwa [abs_div,abs_of_pos hd,one_le_div hd]
  · intro t ht ht'
    exact decay hn hs hf hb ((by positivity : 0 < D/2).trans_le ht) ht'

theorem scales (A : ℝ) : ∀ᶠ N : ℕ in atTop, 16 ≤ N ∧ (log N)^A ≤ (N:ℝ) := by
  have he := ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 1)).comp_tendsto
    tendsto_natCast_atTop_atTop).def (by norm_num : (0:ℝ) < 1)
  filter_upwards [he,eventually_ge_atTop 16] with N h hn
  refine ⟨hn,?_⟩
  change ‖(log N)^A‖ ≤ 1 * ‖(N:ℝ)^(1:ℝ)‖ at h
  rw [rpow_one,one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem normalized {N : ℕ} (hn : 16 ≤ N) (A J B : ℝ) :
    2*(J*(B/(128*(N:ℝ)^3))^2/(7*(width N A/2)^7)) =
      (32768/7)*J*B^2*((N:ℝ)/(log N)^(7*A)) := by
  have hp : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hq : 0 < (N:ℝ) := by linarith
  have hl := log_pos hp
  have hu := rpow_pos_of_pos hl A
  rw [show (7:ℝ)*A = A*((7:ℕ):ℝ) by push_cast; ring,rpow_mul_natCast hl.le]
  unfold width
  field_simp
  ring

/-- The single-period double main term of Paper 4, Theorem 1.1.
    Constants are fixed before the exponent. No unproved wave estimates. -/
theorem double_main {f η : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hs : Function.support f ⊆ Set.Icc (1/3) (5/3))
    (hc : Continuous η) (hz : ∀ t, |t| ≤ 1/2 → η t = 1) (he : ∀ t, 1 ≤ |t| → η t = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, ∀ᶠ N : ℕ in atTop,
      ‖localized N A f η - ((N:ℝ)*(∫ u : ℝ, f u * f (2-u)) : ℝ)‖ ≤
        K * ((N:ℝ)/(log N)^(7*A)) := by
  have hF := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  obtain ⟨B,hB⟩ := (compact hF 4).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv 4 (by norm_num))
  have hG : HasCompactSupport (profile f) :=
    hF.mul_right (f':=fun u => f (2-u))
  have hgc : Continuous (deriv (profile f)) := by
    simpa only [iteratedDeriv_one] using
      (profile_smooth hf).continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨C,hC⟩ := hG.deriv.exists_bound_of_continuous hgc
  have hc' := (norm_nonneg _).trans (hC 0)
  obtain ⟨J,hj,hJ⟩ := eta_bound hc he
  refine ⟨(32768/7)*J*B^2 + (2*C+1),by positivity,?_⟩
  intro A
  filter_upwards [scales A,scales (7*A)] with N hm hN
  have hp : (1:ℝ) < N := by exact_mod_cast (show 1 < N by have := hm.1; omega)
  have hq : 0 < (N:ℝ) := by linarith
  have hl := log_pos hp
  have hw : width N A ≤ 1/2 := by
    rw [width,div_le_iff₀ (by positivity)]
    linarith [hm.2]
  have hv : 1 ≤ (N:ℝ)/(log N)^(7*A) := (one_le_div (by positivity)).mpr hN.2
  have ht := local_main hm.1 hf hs hB hC hc hz he hJ (by unfold width; positivity) hw
  rw [normalized hm.1 A] at ht
  refine ht.trans ?_
  rw [add_mul]
  exact add_le_add le_rfl ((show 2*C ≤ 2*C+1 by linarith).trans
    (le_mul_of_one_le_right (by positivity) hv))

end

#print axioms derivative
#print axioms difference_bound
#print axioms zero_of_span
#print axioms compact
#print axioms chord_pos
#print axioms chord
#print axioms packet_eq
#print axioms shift
#print axioms edges
#print axioms multiplier
#print axioms decay
#print axioms profile_smooth
#print axioms profile_int
#print axioms match_sample
#print axioms eta_bound
#print axioms local_main
#print axioms scales
#print axioms normalized
#print axioms double_main
end GoldbachZfcReduction.Paper4Difference
