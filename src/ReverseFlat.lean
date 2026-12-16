import ReverseLocal

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseFlat
noncomputable section
open Finset Real Filter ReverseModel ReverseRange ReverseShort ReverseLocal Paper7Cut
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def mass (X Y Z R p : ℕ) := ∑ m ∈ Ioc (lower Y Z R p) (upper X R p), ReverseRange.slope p m
def multiple (X Y Z R p a : ℕ) :=
  ∑ b ∈ Ioc (lower Y Z R p/a) (upper X R p/a), ReverseRange.slope p (a*b)

variable {X Y Z R D p a : ℕ}

theorem discrepancy (hy : 1 ≤ log Y) (hp : Y < p) (ha : 0 < a) :
    |multiple X Y Z R p a - mass X Y Z R p * (a:ℝ)⁻¹| ≤ 4 := by
  let f := fun m : ℕ => (if a ∣ m then (1:ℝ) else 0) - (a:ℝ)⁻¹
  have hf (N : ℕ) : |∑ m ∈ Ioc 0 N, f m| ≤ 1 := by
    unfold f
    rw [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    simpa only [Nat.modEq_zero_iff_dvd] using ReverseCycle.count ha 0 N
  have hh (m : ℕ) (hm : m ∈ Ioc (lower Y Z R p) (upper X R p)) : Y < m :=
    lt_of_le_of_lt ((le_max_left Y Z).trans (le_max_left _ _)) (mem_Ioc.mp hm).1
  have hs := ReverseAbel.estimate (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)
    (L:=lower Y Z R p) (N:=upper X R p) (f:=f) (w:=ReverseRange.slope p) (fun t _ => hf t) (fun m hm => bounds hy hp (hh m hm))
    (fun i hi _ _ hij => decreasing hy (hh i hi) hij p)
  rw [multiple,← reindex ha _ _ (ReverseRange.slope p),mass,sum_filter,sum_mul,← sum_sub_distrib]
  norm_num only [f,mul_sub,mul_ite,mul_one,mul_zero] at hs
  exact hs.trans (by norm_num)

theorem biasBound (hl : 1 ≤ log X) (hd : D ≤ X) (ha : 0 < a) :
    |bias X a D| ≤ 3*a*(log X)^2 := by
  have hh := ProgressionBridge.local_unit (X:=X) ha
  have ht : |avg X a D| ≤ log X*a*(2*log X) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hv : ∑ d ∈ Icc 2 D, (d:ℝ)⁻¹ ≤ 2*log X :=
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide : 1 ≤ 2) hd)
        (fun _ _ _ => by positivity)).trans ((DivisorTail.harmonic X).trans (by linarith))
    apply le_trans _ (mul_le_mul_of_nonneg_left hv
      (mul_nonneg (log_natCast_nonneg X) (Nat.cast_nonneg _)))
    rw [mul_sum]
    refine sum_le_sum fun d hm => ?_
    obtain ⟨hl',hu⟩ := mem_Icc.mp hm
    have hr := ReverseLocal.size (X:=X) ha (by omega : 0 < d)
    rw [abs_mul,abs_of_nonneg hr.1,mul_assoc]
    exact mul_le_mul (BadModulus.weight_bound (by omega) (hu.trans hd)) hr.2 hr.1 (log_natCast_nonneg _)
  apply (abs_sub _ _).trans ((add_le_add le_rfl ht).trans ?_)
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.1)]
  linarith only [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) a) hh.2,
    mul_le_mul_of_nonneg_left (show 1 ≤ (log X)^2 from one_le_pow₀ hl) (Nat.cast_nonneg (α:=ℝ) a)]

theorem lengthBound (hy : 1 ≤ log Y) (hp : Y < p) (ha : 0 < a) :
    |multiple X Y Z R p a| * a ≤ 2*(X:ℝ)*(p:ℝ)⁻¹ := by
  have h0 : 0 < p := by omega
  have hs : |multiple X Y Z R p a| ≤ 2*↑(upper X R p/a) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _b ∈ Ioc (lower Y Z R p/a) (upper X R p/a), (2:ℝ))
    · refine sum_le_sum fun b hb => ?_
      have hv := (mem_Ioc.mp ((divide ha _ _ b).mp hb)).1
      have ht := bounds hy hp (lt_of_le_of_lt ((le_max_left Y Z).trans (le_max_left _ _)) hv)
      rw [abs_of_nonneg ht.1]
      exact ht.2
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le _ _) (by norm_num)
  have hu : (upper X R p/a)*a*p ≤ X :=
    (Nat.mul_le_mul_right _ (Nat.div_mul_le_self (upper X R p) a)).trans
      (((Nat.le_div_iff_mul_le h0).mp (show upper X R p ≤ (X-2)/p from min_le_left _ _)).trans
        (Nat.sub_le _ _))
  apply (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hi : (↑(upper X R p/a):ℝ)*a*p ≤ X := by exact_mod_cast hu
  linarith only [hi]

def fact (X Y R Z D p a : ℕ) :=
  (log p * mass X Y Z R p) * (weight a * (a:ℝ)⁻¹ * bias X a D)

theorem single {U : ℕ} (hl : 1 ≤ log X) (hy : 1 ≤ log Y) (hu : U ≤ Y)
    (hd : D ≤ X) (hp : p ∈ outer X Y Z) (hh : a ∈ Icc 2 U) (R : ℕ) :
    |smooth X Y R Z D p a - fact X Y R Z D p a| ≤
      (log X)^4 * (8*X*((p:ℝ)⁻¹)^2 + 12*U) := by
  obtain ⟨h1,h2,_,h4⟩ := prime hp
  obtain ⟨ha',haU⟩ := mem_Icc.mp hh
  have ha : 0 < a := by omega
  have hg := (mem_filter.mp hp).2.1
  have hw : |log p * weight a| ≤ (log X)^2 := by
    rw [abs_mul,abs_of_nonneg (log_natCast_nonneg _),sq]
    exact mul_le_mul (log_le_log (by exact_mod_cast h1.pos) (by exact_mod_cast h4))
      (BadModulus.weight_bound ha (by omega)) (abs_nonneg _) (log_natCast_nonneg _)
  let M := multiple X Y Z R p a
  let V := mass X Y Z R p
  have hv : |M| * (a:ℝ) ≤ 2*X*(p:ℝ)⁻¹ := lengthBound hy h2 ha
  have ht : |M - V * (a:ℝ)⁻¹| ≤ 4 := discrepancy hy h2 ha
  have he : smooth X Y R Z D p a - fact X Y R Z D p a =
      log p * weight a * (M*(bias X (p*a) D - bias X a D) +
        (M - V*(a:ℝ)⁻¹)*bias X a D) := by
    rw [smooth,batch,← sum_mul,fact]
    unfold M V multiple
    ring
  rw [he,abs_mul]
  apply (mul_le_mul hw (abs_add_le _ _) (abs_nonneg _) (sq_nonneg _)).trans
  rw [abs_mul,abs_mul]
  have hq := ReverseLocal.difference hg ha (by omega) hd hl
  have hv' := mul_le_mul_of_nonneg_left hq (abs_nonneg M)
  apply (mul_le_mul_of_nonneg_left (add_le_add hv'
    (mul_le_mul ht (biasBound hl hd ha) (abs_nonneg _) (by norm_num))) (sq_nonneg _)).trans
  have h5 := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ 4*(log X)^4*(p:ℝ)⁻¹ by positivity)
  have h6 := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ U by exact_mod_cast haU)
    (show 0 ≤ 12*(log X)^4 by positivity)
  linarith only [h5,h6]

end

#print axioms discrepancy
#print axioms biasBound
#print axioms lengthBound
#print axioms single
end GoldbachZfcReduction.ReverseFlat
