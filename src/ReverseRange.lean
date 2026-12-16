import ReverseAbel

set_option autoImplicit false
namespace GoldbachZfcReduction.ReverseRange
noncomputable section
open Finset Real Filter PowerLengths SplitLines SplitLambda RoughThin
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical

def outer (X Y Z : ℕ) := (Ioc Y X).filter fun p => good X p ∧ p ≤ Z
def lower (Y Z R p : ℕ) := max (max Y Z) (R/p)
def upper (X R p : ℕ) := min (stop X p) ((X-R-1)/p)
def slope (p m : ℕ) := (log p)⁻¹ + (log m)⁻¹

variable {X Y Z R p m a : ℕ}

theorem membership (hp : 0 < p) (hz : p ≤ Z) :
    m ∈ Ioc (lower Y Z R p) (upper X R p) ↔ m ∈ Ioc Y (stop X p) ∧ keep X Z R p m := by
  simp only [mem_Ioc,lower,upper,keep,SplitRows.central,ShiftFibres.index,max_lt_iff,le_min_iff,
    Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,mul_comm m p]
  by_cases hm : 0 < m
  · have := Nat.mul_pos hp hm
    omega
  omega

theorem divide (ha : 0 < a) (L U b : ℕ) :
    b ∈ Ioc (L/a) (U/a) ↔ a*b ∈ Ioc L U := by
  rw [mem_Ioc,mem_Ioc,Nat.div_lt_iff_lt_mul ha,Nat.le_div_iff_mul_le ha,mul_comm b a]

theorem reindex (ha : 0 < a) (L U : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ (Ioc L U).filter (fun m => a ∣ m), f m) =
      ∑ b ∈ Ioc (L/a) (U/a), f (a*b) := by
  symm
  apply sum_bij (fun b _ => a*b)
  · exact fun b hb => mem_filter.mpr ⟨(divide ha L U b).mp hb,dvd_mul_right a b⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  · intro m hm
    obtain ⟨hu,b,rfl⟩ := mem_filter.mp hm
    exact ⟨b,(divide ha L U b).mpr hu,rfl⟩
  · intro b hb; rfl

theorem small (hp : 0 < p) (hx : 2 ≤ X) :
    p*a*(upper X R p/a) < X := by
  have hh := Nat.mul_le_mul_left p (Nat.mul_div_le (upper X R p) a)
  rw [mul_assoc]
  apply lt_of_le_of_lt hh
  have hv : upper X R p ≤ (X-2)/p := min_le_left _ _
  rw [mul_comm]
  exact ((Nat.le_div_iff_mul_le hp).mp hv).trans_lt (by omega)

theorem logBound (hy : 1 ≤ log Y) (hm : Y < m) : 1 ≤ log m := by
  have hh : 0 < Y := by
    by_contra! h;norm_num [Nat.eq_zero_of_le_zero h] at hy
  exact hy.trans (log_le_log (by exact_mod_cast hh) (by exact_mod_cast hm.le))

theorem bounds (hy : 1 ≤ log Y) (hp : Y < p) (hm : Y < m) :
    0 ≤ slope p m ∧ slope p m ≤ 2 := by
  have hh := logBound hy hp
  have ht := logBound hy hm
  unfold slope
  exact ⟨add_nonneg (inv_nonneg.mpr (zero_le_one.trans hh)) (inv_nonneg.mpr (zero_le_one.trans ht)),
    by linarith [inv_le_one_of_one_le₀ hh,inv_le_one_of_one_le₀ ht]⟩

theorem decreasing (hy : 1 ≤ log Y) (hm : Y < m) {n : ℕ} (hn : m ≤ n) (p : ℕ) :
    slope p n ≤ slope p m := by
  apply add_le_add le_rfl
  exact (inv_le_inv₀ (by linarith [logBound hy (hm.trans_le hn)] : 0 < log n)
    (by linarith [logBound hy hm] : 0 < log m)).mpr
      (log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hn))

def box (X Y Z U : ℕ) := (outer X Y Z) ×ˢ Icc 2 U
def modOf (z : ℕ × ℕ) := z.1*z.2

variable {U : ℕ}

theorem prime (h : p ∈ outer X Y Z) : Nat.Prime p ∧ Y < p ∧ p ≤ Z ∧ p ≤ X := by
  obtain ⟨hi,hg,hz⟩ := mem_filter.mp h
  exact ⟨hg.1,(mem_Ioc.mp hi).1,hz,(mem_Ioc.mp hi).2⟩

theorem unique (hu : U ≤ Y) : Set.InjOn modOf (box X Y Z U) := by
  rintro ⟨p,a⟩ h ⟨r,b⟩ g (he : p*a=r*b)
  obtain ⟨hp,ha⟩ := mem_product.mp h
  obtain ⟨hr,hb⟩ := mem_product.mp g
  obtain ⟨h1,h2,_⟩ := prime hp
  have hd : p ∣ r*b := by rw [← he];exact dvd_mul_right p a
  have hlt : b < p := ((mem_Icc.mp hb).2.trans hu).trans_lt h2
  have hv : p ∣ r := (h1.dvd_mul.mp hd).resolve_right
    (Nat.not_dvd_of_pos_of_lt (by linarith [(mem_Icc.mp hb).1]) hlt)
  have : p = r := ((prime hr).1.eq_one_or_self_of_dvd p hv).resolve_left h1.ne_one
  subst r
  rw [Nat.eq_of_mul_eq_mul_left h1.pos he]

theorem total (hu : U ≤ Y) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    (∑ p ∈ outer X Y Z, ∑ a ∈ Icc 2 U, f (p*a)) ≤ ∑ q ∈ Icc 1 (Z*U), f q := by
  have h : (box X Y Z U).image modOf ⊆ Icc 1 (Z*U) := by
    intro q hq
    obtain ⟨⟨p,a⟩,hm,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,ha⟩ := mem_product.mp hm
    obtain ⟨h1,_,h2,_⟩ := prime hp
    exact mem_Icc.mpr ⟨Nat.mul_pos h1.pos (by linarith [(mem_Icc.mp ha).1]),
      Nat.mul_le_mul h2 (mem_Icc.mp ha).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (fun q _ _ => hf q))
  rw [sum_image (unique hu),box,sum_product]
  exact le_rfl

theorem sqfree (hu : U ≤ Y) (hp : p ∈ outer X Y Z) (ha : a ∈ Icc 2 U) (hs : Squarefree a) :
    Squarefree (p*a) := by
  obtain ⟨h1,h2,_⟩ := prime hp
  have hd := Nat.not_dvd_of_pos_of_lt (by linarith [(mem_Icc.mp ha).1] : 0 < a)
    (((mem_Icc.mp ha).2.trans hu).trans_lt h2)
  exact (Nat.squarefree_mul (h1.coprime_iff_not_dvd.mpr hd)).mpr ⟨h1.squarefree,hs⟩

end

#print axioms membership
#print axioms divide
#print axioms reindex
#print axioms small
#print axioms logBound
#print axioms bounds
#print axioms decreasing
#print axioms prime
#print axioms unique
#print axioms total
#print axioms sqfree
end GoldbachZfcReduction.ReverseRange
