import ProductRows

set_option autoImplicit false
namespace GoldbachZfcReduction.ProductBands
noncomputable section
open Finset Real Paper7PrimeRows PowerLengths ProductRows VaughanSieve VaughanBilinear
open VaughanBands (bands width height range_of_row dimensions)
open VaughanProduct (K kpos expenses)
open scoped Classical

def left (X Y j : ℕ) := (active X Y).filter (fun p => Nat.log 2 p = j)
def right (X Y j : ℕ) := (active X Y).filter (fun m => m ≤ height X j)
def part (X Y j : ℕ) (i : Index) :=
  maximal X (left X Y j) (right X Y j) (fun _ => 1) (fun m => (log m:ℂ)) i

variable {X Y p j : ℕ}

theorem in_rows (hp : p ∈ active X Y) : p ∈ VaughanBands.rows X Y :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨(extent hp).1,(extent hp).2.1⟩,
    (bounds hp).1,(extent hp).2.2⟩

theorem in_strip (hp : p ∈ left X Y j) : p ∈ VaughanBands.strip X Y j :=
  mem_filter.mpr ⟨in_rows (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem split (X Y : ℕ) (i : Index) :
    ‖raw X Y i‖ ≤ ∑ j ∈ bands X Y, part X Y j i := by
  have ha : ∀ p ∈ active X Y, Nat.log 2 p ∈ bands X Y :=
    fun p h => mem_image_of_mem _ (in_rows h)
  rw [raw,block,← sum_fiberwise_of_maps_to ha]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  have ht : X-2 ∈ range (X+1) := mem_range.mpr (by omega)
  apply le_trans _ (le_sup' (fun u => ‖block (left X Y j) (right X Y j)
    (fun _ => 1) (fun m => (log m:ℂ)) i u‖) ht)
  apply le_of_eq
  apply congrArg norm
  refine sum_congr rfl fun p hp => ?_
  symm
  apply sum_subset (filter_subset _ _)
  intro m hm he
  apply if_neg
  intro h
  have hl := (range_of_row (in_strip (show p ∈ left X Y j from hp))).2.1
  apply he
  refine mem_filter.mpr ⟨hm,(Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)).mpr ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hl).trans (h.trans (Nat.sub_le _ _))

theorem energy_pair {s t : Finset ℕ} {M N : ℕ} (hs : s ⊆ Icc 1 M) (ht : t ⊆ Icc 1 N)
    (hl : 1 ≤ log X) (hn : N ≤ X) (hp : M*N ≤ 2*X) :
    energy s (fun _ => 1) * energy t (fun m => (log m:ℂ)) ≤ 16*X*(log X)^6 := by
  have h0 : 0 ≤ log X := by linarith
  have hu : energy s (fun _ => 1) ≤ M := by
    simpa [energy] using (show (s.card:ℝ) ≤ (Icc 1 M).card by exact_mod_cast card_le_card hs)
  have hv : energy t (fun m => (log m:ℂ)) ≤ N*(log X)^2 := by
    apply le_trans (b:=∑ _m ∈ Icc 1 N, (log X)^2) _ (by simp)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun m _ _ => sq_nonneg _))
    refine sum_le_sum fun m hm => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    obtain ⟨h1,h2⟩ := mem_Icc.mp (ht hm)
    exact pow_le_pow_left₀ (log_natCast_nonneg _)
      (log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2.trans hn)) _
  apply (mul_le_mul hu hv (by unfold energy; positivity) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul ((show (M:ℝ)*N ≤ 2*X by exact_mod_cast hp).trans
    (by linarith [Nat.cast_nonneg (α:=ℝ) X])) (pow_le_pow_right₀ hl (by decide)) (sq_nonneg _) (by positivity)

theorem product_bound {A : ℝ} {Q M N D X : ℕ} {s t : Finset ℕ}
    (hs : s ⊆ Icc 1 M) (ht : t ⊆ Icc 1 N) (hl : 1 ≤ log X) (hn : N ≤ X)
    (ha : 0 < A) (hq : A ≤ Q) (hu : (Q:ℝ)*A ≤ √X) (hd : A^2 ≤ D)
    (hw : M*D ≤ 2*X) (hh : N*D ≤ 2*X) (hp : M*N ≤ 2*X) :
    √(budget Q M s (fun _ => 1) * budget Q N t (fun m => (log m:ℂ))) ≤
      4*K*(X/A)*Q*(log X)^3 := by
  have hk := kpos
  have h0 : 0 ≤ log X := by linarith
  have h1 := expenses ha hq hu hd hw hh hp
  have h2 := energy_pair hs ht hl hn hp
  have h3 := mul_le_mul h1 h2 (by unfold energy; positivity) (by positivity)
  apply (sqrt_le_left (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < A^2 by positivity)
  unfold budget
  refine le_trans (b:=(A^2*(cost Q M * cost Q N)) * (energy s (fun _ => 1) *
    energy t (fun m => (log m:ℂ)))) (by apply le_of_eq; ring) ?_
  refine h3.trans ?_
  apply le_of_eq
  field_simp
  ring

theorem one_band {X Q D j : ℕ} {A : ℝ} (hl : 1 ≤ log X) (hq : 0 < Q)
    (ha : 0 < A) (hb : A ≤ Q) (hu : (Q:ℝ)*A ≤ √X) (hd : A^2 ≤ D)
    (hj : j ∈ bands X D) :
    (∑ i ∈ family Q, wt i * part X D j i) ≤ 32*K*(X/A)*Q*(log X)^4 := by
  obtain ⟨hm,hn,hmx,hnx,hp,hw,hh⟩ := dimensions hj
  have hs : ∀ m ∈ left X D j, 0 < m ∧ m ≤ width X j :=
    fun m h => ⟨(range_of_row (in_strip h)).1,(range_of_row (in_strip h)).2.2⟩
  have ht : ∀ n ∈ right X D j, 0 < n ∧ n ≤ height X j := fun _ h => ⟨(extent (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have he := all_cutoffs hq hm hn X hs ht (fun _ => 1) (fun m => (log m:ℂ))
  have hi : left X D j ⊆ Icc 1 (width X j) := fun m h => mem_Icc.mpr (hs m h)
  have hg := product_bound hi (fun m h => mem_Icc.mpr (ht m h)) hl hnx ha hb hu hd hw hh hp
  have hr := VaughanTail.cost_log hl hm hn hmx hnx
  have hn' : 0 ≤ log X := by linarith
  exact he.trans ((mul_le_mul hr hg (sqrt_nonneg _) (by positivity)).trans
    (by apply le_of_eq; ring))

theorem full {X Q D : ℕ} {A : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ log X) (hq : 0 < Q)
    (ha : 0 < A) (hb : A ≤ Q) (hu : (Q:ℝ)*A ≤ √X) (hd : A^2 ≤ D) :
    (∑ i ∈ family Q, wt i * ‖raw X D i‖) ≤ 96*K*(X/A)*Q*(log X)^5 := by
  have hh := sum_le_sum (s:=family Q) fun i _ =>
    mul_le_mul_of_nonneg_left (split X D i) (wt_nonneg i)
  simp only [mul_sum] at hh
  rw [sum_comm] at hh
  refine hh.trans ((sum_le_card_nsmul _ _ _ fun j hj => one_band hl hq ha hb hu hd hj).trans ?_)
  rw [nsmul_eq_mul]
  have hk := kpos
  refine (mul_le_mul_of_nonneg_right (VaughanBands.count hx hl D) (by positivity)).trans ?_
  apply le_of_eq
  ring

end

#print axioms in_rows
#print axioms in_strip
#print axioms split
#print axioms energy_pair
#print axioms product_bound
#print axioms one_band
#print axioms full
end GoldbachZfcReduction.ProductBands
