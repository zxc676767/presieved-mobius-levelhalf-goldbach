import EulerLocal

/- C2 is defined by the exact finite products printed in Paper 7.
   Convergence, identification, and a uniform positive lower bound follow. -/
set_option autoImplicit false
namespace GoldbachZfcReduction.Paper7Series
noncomputable section
open Finset Filter EulerLocal KernelSeries
open scoped Topology

def C2 := limUnder atTop twinProd
def singular (X : ℕ) := 2*C2*adjust X

theorem limiting {m : ℕ} (hm : 0 < m) (he : Even m) :
    Tendsto (fun N => 2*twinProd N*adjust m) atTop (𝓝 (series m)) := by
  apply (product hm).congr'
  filter_upwards [eventually_gt_atTop 2,eventually_gt_atTop m] with N ht hn
  exact split_product hm he ht hn

theorem convergence : Tendsto twinProd atTop (𝓝 C2) := by
  have ht := (limiting (by decide : 0 < (2:ℕ)) (by decide)).div_const (2:ℝ)
  have ha : adjust 2 = 1 := by
    rw [adjust,Nat.prime_two.primeFactors,filter_eq_empty_iff.mpr (by simp),prod_empty]
  have hs : Tendsto twinProd atTop (𝓝 (series 2 / 2)) := by
    apply ht.congr'
    filter_upwards with N
    simp only [ha,mul_one]
    ring
  unfold C2
  rw [hs.limUnder_eq]
  exact hs

theorem identify {m : ℕ} (hm : 0 < m) (he : Even m) : series m = singular m :=
  tendsto_nhds_unique (limiting hm he) ((convergence.const_mul 2).mul_const (adjust m))

theorem all_numbers {N : ℕ} (hn : 3 ≤ N) :
    (∏ p ∈ Ico 3 N, twin p) = ((N:ℝ)-1)/(2*((N:ℝ)-2)) := by
  induction N,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast h
    have h1 : (n:ℝ)-1 ≠ 0 := by linarith
    have h2 : (n:ℝ)-2 ≠ 0 := by linarith
    rw [prod_Ico_succ_top h,ih,twin,Nat.cast_succ,add_sub_cancel_right,
      show (n:ℝ)+1-2 = n-1 by ring]
    field_simp
    ring

theorem lower : 1/2 ≤ C2 := by
  apply ge_of_tendsto convergence
  filter_upwards [eventually_ge_atTop 3] with N hn
  have hs : oddSet N ⊆ Ico 3 N := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨hp2,(Nat.mem_primesBelow.mp hp1).1⟩
  have hu : ∀ p ∈ Ico 3 N, 0 ≤ twin p := by
    intro p hp
    have ht : (3:ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
    rw [twin,sub_nonneg,div_le_iff₀ (by nlinarith)]
    nlinarith
  have hv : (∏ p ∈ Ico 3 N \ oddSet N, twin p) ≤ 1 :=
    prod_le_one (fun p hp => hu p (mem_sdiff.mp hp).1)
      (fun p _ => by unfold twin; exact sub_le_self _ (by positivity))
  apply le_trans _ (show (∏ p ∈ Ico 3 N, twin p) ≤ twinProd N by
    rw [← prod_sdiff hs]
    exact mul_le_of_le_one_left (prod_nonneg fun p hp => hu p (hs hp)) hv)
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast hn
  rw [all_numbers hn,le_div_iff₀ (by linarith)]
  linarith

theorem positive (X : ℕ) : 1 ≤ singular X := by
  have ha : 1 ≤ adjust X := by
    unfold adjust
    have hb : (∏ _p ∈ X.primeFactors.filter (fun p => 2 < p), (1:ℝ)) = 1 := prod_const_one
    refine le_trans hb.ge (prod_le_prod (fun _ _ => by norm_num) ?_)
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [correction,le_div_iff₀ (by linarith)]
    linarith
  exact one_le_mul_of_one_le_of_one_le (by linarith [lower] : 1 ≤ 2*C2) ha

end

#print axioms limiting
#print axioms convergence
#print axioms identify
#print axioms all_numbers
#print axioms lower
#print axioms positive
end GoldbachZfcReduction.Paper7Series
