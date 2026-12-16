import PairPrefix

set_option autoImplicit false
namespace GoldbachZfcReduction.PairAbel
noncomputable section
open Finset Real Filter PairPrefix PairPure
open scoped Classical

theorem absolute {ι : Type} {s : Finset ι} {X : ℕ} {C : ℝ}
    (a : ι → ℝ) (d e : ι → ℕ) (hd : ∀ i ∈ s, d i ≤ X) (he : ∀ i ∈ s, e i ≤ X)
    (h : ∀ t < X, ∀ u < X, |∑ i ∈ s, (if t < d i ∧ u < e i then a i else 0)| ≤ C) :
    |∑ i ∈ s, a i * log (d i) * log (e i)| ≤ C*(log X)^2 := by
  rw [abs_le,pow_two,← mul_assoc]
  constructor
  · rw [neg_le,← sum_neg_distrib]
    simp only [← neg_mul]
    apply PairLayer.two (fun i => -a i) d e hd he
    intro t ht u hu
    have hv := (abs_le.mp (h t ht u hu)).1
    rw [neg_le,← sum_neg_distrib] at hv
    simpa only [apply_ite (fun x : ℝ => -x),neg_zero] using hv
  · exact PairLayer.two a d e hd he (fun t ht u hu => (abs_le.mp (h t ht u hu)).2)

theorem bound {X Y Z R D : ℕ} (hx : Even X) {B : ℝ}
    (h : ∀ u t : ℕ, t ≤ X → |PairPrefix.sum X Y Z R D u t| ≤ B) :
    |SplitLines.sum X Y Z R D| ≤ 4*B*(log X)^2 := by
  let f := amount X Y Z R D
  let n := PairPure.second X Y Z R D
  let s := LagIndex.nodes X Y Z R D
  have hn (a) (ha : a ∈ s) : n a ≤ X := (PairPure.limits ha).2
  have ha : |∑ a ∈ s, f a * log (↑(X-n a):ℝ) * log (n a)| ≤ 2*B*(log X)^2 := by
    apply absolute f (fun a => X-n a) n (fun a _ => Nat.sub_le _ _) hn
    intro u _ v _
    simp only [f,n,s]
    rw [PairPrefix.right,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h _ _ (Nat.sub_le _ _))
      (h _ _ ((min_le_left ..).trans (Nat.sub_le _ _))))
  have hb : |∑ a ∈ s, f a * log (col a) * log (n a)| ≤ 2*B*(log X)^2 := by
    apply absolute f col n (fun _ hi => (column hi).2.1) hn
    intro u _ v _
    simp only [f,n,s]
    rw [PairPrefix.left,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h _ _ le_rfl) (h _ _ (min_le_left ..)))
  have hh : SplitLines.sum X Y Z R D =
      (∑ a ∈ s, f a * log (↑(X-n a):ℝ) * log (n a)) - ∑ a ∈ s, f a * log (col a) * log (n a) := by
    rw [PairPure.exact_sum hx,← sum_sub_distrib]
    refine sum_congr rfl fun a hi => ?_
    change amount X Y Z R D a * log (PairPure.first X Y Z R D a) * log (n a) = _
    simp only [log_eq hi,mul_sub,sub_mul,f,n]
  rw [hh]
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by apply le_of_eq;ring))

end

#print axioms absolute
#print axioms bound
end GoldbachZfcReduction.PairAbel
