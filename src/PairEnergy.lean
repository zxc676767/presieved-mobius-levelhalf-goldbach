import LagSpacing

set_option autoImplicit false
namespace GoldbachZfcReduction.PairEnergy
noncomputable section
open Finset Real Filter LineFlip LineMoment LineSequence LineEnergy LagShift LagTrim
open scoped Classical

abbrev Law := ℕ × ℕ → ℕ → ℝ

def norm (X Y Z R D : ℕ) (z : Law) :=
  ∑ r ∈ rows X Y Z D, wt r * (∑ i ∈ range (size X Y Z R D r), z r i)^2

def cross (X Y Z R D G : ℕ) (z : Law) :=
  ∑ r ∈ rows X Y Z D, wt r * kept (size X Y Z R D r) 0 (z r) (LagTrim.test X Y Z R D G r)

variable {X Y Z R D G : ℕ} {r : ℕ × ℕ}

theorem big (hr : r ∈ rows X Y Z D) {i : ℕ} (hi : i < size X Y Z R D r) :
    1 ≤ heightAt X Y Z R D r i ∧ heightAt X Y Z R D r i ≤ heightAt X Y Z R D r i ^ 3 := by
  have hh : 1 ≤ heightAt X Y Z R D r i := LagMass.positive (LagIndex.info hr hi).1
  exact ⟨hh,le_self_pow₀ hh (by decide)⟩

theorem row (hr : r ∈ rows X Y Z D) (hG : 1 ≤ G) (hw : r.1*r.2*G ≤ X)
    (R : ℕ) (z : ℕ → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    let N := size X Y Z R D r
    (G:ℝ) * (wt r * (∑ i ∈ range N, z i)^2 -
      2*(wt r * kept N 0 z (LagTrim.test X Y Z R D G r))) ≤
        13*X*∑ i ∈ range N, heightAt X Y Z R D r i ^ 3 := by
  let N := size X Y Z R D r
  let f := fun i => heightAt X Y Z R D r i ^ 3
  have hp := (wt_pos hr).le
  have hx : wt r * (G:ℝ) ≤ X := by unfold wt;exact_mod_cast hw
  have h1 : wt r * (N:ℝ) ≤ 2*X := by
    have h0 : r.1*r.2*N ≤ X+r.1*r.2 := span hr R
    have hh := (Nat.le_mul_of_pos_right _ hG).trans hw
    unfold wt
    exact_mod_cast (show r.1*r.2*N ≤ 2*X by omega)
  have h2 (i) : z i ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
  have h3 (i) (hi : i < N) : 1 ≤ f i := (big hr hi).1.trans (big hr hi).2
  have hf : 0 ≤ ∑ i ∈ range N, f i :=
    sum_nonneg fun i hi => zero_le_one.trans (h3 i (mem_range.mp hi))
  have ha : (∑ i ∈ range N, z i)^2 - 2*distant N z 0 ≤ ∑ i ∈ range N, f i := by
    have hd := (abs_le.mp (discard N z 0)).2
    simp only [Nat.cast_zero,mul_zero,add_zero,one_mul] at hd
    exact hd.trans (sum_le_sum fun i hi => (h2 i).trans (h3 i (mem_range.mp hi)))
  have hb : (G:ℝ) * (distant N z 0 - kept N 0 z (LagTrim.test X Y Z R D G r)) ≤
      3*N*(∑ i ∈ range N, f i) := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
    apply (LagShift.compare (N:=N) (P:=LagTrim.test X Y Z R D G r) 0 G
      (fun h i hi => stable hr G h i hi) z).trans
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hu := mem_range.mp hi
    have hn : 0 ≤ heightAt X Y Z R D r i := zero_le_one.trans (big hr hu).1
    apply (mul_le_mul (per_node hr hu G) (h2 i) (sq_nonneg _) (by positivity)).trans
    change (N:ℝ) * (3 * heightAt X Y Z R D r i) * 1 ≤ 3 * N * f i
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (big hr hu).2 (Nat.cast_nonneg (α:=ℝ) N)]
  have he := (mul_le_mul_of_nonneg_left ha (mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) G))).trans
    (mul_le_mul_of_nonneg_right hx hf)
  have ht := mul_le_mul_of_nonneg_left hb hp
  change (G:ℝ) * (wt r * (∑ i ∈ range N, z i)^2 -
    2*(wt r * kept N 0 z (LagTrim.test X Y Z R D G r))) ≤ 13*X*∑ i ∈ range N, f i
  linarith only [he,ht,mul_le_mul_of_nonneg_right h1 hf]

theorem total (hG : 1 ≤ G) (hw : ∀ r ∈ rows X Y Z D, r.1*r.2*G ≤ X)
    (R : ℕ) (z : Law) (hz : ∀ r i, |z r i| ≤ 1) :
    (G:ℝ)*(PairEnergy.norm X Y Z R D z - 2*cross X Y Z R D G z) ≤
      26*(X:ℝ)^2*VaughanDivisors.H X ^ (32:ℕ) := by
  rw [PairEnergy.norm,cross,mul_sum,← sum_sub_distrib,mul_sum]
  apply (sum_le_sum (fun r hr => row hr hG (hw r hr) R (z r) (hz r))).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (LagMass.total X Y Z R D)
    (by positivity : 0 ≤ 13*(X:ℝ))).trans (le_of_eq (by ring))

end

#print axioms big
#print axioms row
#print axioms total
end GoldbachZfcReduction.PairEnergy
