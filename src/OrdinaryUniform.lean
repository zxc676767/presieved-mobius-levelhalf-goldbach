import OrdinaryRange

/- Separate the unconditional loss from the ordinary cancellation assumption. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.OrdinaryUniform
noncomputable section
open Filter Finset CoprimeKernel KernelSupport SquareScales OrdinaryRange

theorem saving {X m : ℕ} {C : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X)
    (hc : 0 ≤ C) (hk : ((exceptional m).card:ℝ) ≤ C * root X (1/128)) :
    ((exceptional m).card:ℝ)*(1+Real.log X)^3/Real.sqrt (root X (1/48)) ≤
      8*C*(Real.log X)^3/root X (1/384) := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
  have hg : 0 < Real.log X := by linarith
  have he : Real.sqrt (root X (1/48)) = root X (1/128)*root X (1/384) := by
    unfold root
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    norm_num
  rw [he]
  have hv : (1+Real.log X)^3 ≤ (2*Real.log X)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul hk hv (by positivity) (by unfold root; positivity))
    (by unfold root; positivity)) ?_
  rw [div_le_div_iff₀ (by unfold root; positivity) (by unfold root; positivity)]
  exact le_of_eq (by ring)

theorem short {L A K : ℝ} (hl : 1 ≤ L) (hk : 0 ≤ K) :
    K*(24:ℝ)^(A+4)/L^(A+4)*(1+L) ≤ 2*K*(24:ℝ)^(A+4)/L^(A+3) := by
  have hp : 0 < L := by linarith
  have he : L^(A+4) = L^(A+3)*L := by
    rw [← Real.rpow_add_one hp.ne' (A+3)]
    congr 1
    ring
  apply le_trans (mul_le_mul_of_nonneg_left (show 1+L ≤ 2*L by linarith)
    (show 0 ≤ K*(24:ℝ)^(A+4)/L^(A+4) by positivity))
  rw [he,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem absorb {X : ℕ} {A C : ℝ} (hl : 1 ≤ Real.log X) (hc : 0 ≤ C)
    (hr : (Real.log X)^(A+6) ≤ root X (1/384)/2) :
    8*C*(Real.log X)^3/root X (1/384) ≤ 4*C/(Real.log X)^(A+3) := by
  have hp : 0 < Real.log X := by linarith
  have hv : 0 < root X (1/384) := by linarith [Real.rpow_pos_of_pos hp (A+6)]
  have he : (Real.log X)^3*(Real.log X)^(A+3) = (Real.log X)^(A+6) := by
    rw [← Real.rpow_natCast (Real.log X) 3,← Real.rpow_add hp]
    norm_num
    congr 1
    ring
  rw [div_le_div_iff₀ hv (by positivity),mul_assoc,he]
  linarith only [mul_le_mul_of_nonneg_left hr hc]

theorem uniform (h : Decay) {A : ℝ} (ha : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ X : ℕ in atTop, ∀ m u : ℕ, 0 < m → m ≤ X^2 →
      root X (1/12) ≤ u → u ≤ X → |Paper7Square.plain m u| ≤ M/(Real.log X)^(A+3) := by
  obtain ⟨K,hk,hk'⟩ := h (A+4) (by linarith)
  obtain ⟨C,hc,hc'⟩ := ExceptionalCount.scaled
  refine ⟨2*K*(24:ℝ)^(A+4)+4*C,by positivity,?_⟩
  filter_upwards [at_scale (by linarith : 0 < A+4) hk hk',ranges ha,
    margin (A+6) (1/384) (by norm_num),eventually_ge_atTop 2] with X hs hr ht hx
  have hl := hr.1
  have hp : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hg : 0 < Real.log X := by linarith
  intro m u hm hm' hu hu'
  have hv := KernelTransfer.finite_bound hm hu' (Real.rpow_pos_of_pos hp (1/48))
    (show 0 ≤ K*(24:ℝ)^(A+4)/(Real.log X)^(A+4) by positivity)
    (fun d hd hd' => hs u d hu (mem_Icc.mp hd).1 hd')
  rw [add_div]
  exact hv.trans (add_le_add (short hl hk)
    ((saving (by omega) hl hc (hc' X m hx hm hm')).trans (absorb hl hc ht)))

end

#print axioms saving
#print axioms short
#print axioms absorb
#print axioms uniform
end GoldbachZfcReduction.OrdinaryUniform
