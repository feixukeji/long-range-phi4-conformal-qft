import ConformalPhi4.WardBlockBridges

/-! The connected terminal ratio decays uniformly on the periodic lattice. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} 
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) pairTailEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
open FluctuationLaw Wick
variable [NeZero P.L] {x : A.Tangent} {φ : Sm} {z : ℂ}
    (hc : A.Critical g m) (hx : ‖x‖ ≤ 1/10)
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)
    (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL)

variable {u v : Activities a} {b b' : ℝ} {i j : Site a} {d : ℕ} {κ τ : ℝ}
    (hu : NormBound A κ u b) (hv : NormBound A τ v b')
    (hi : At i u) (hj : At j v) (hd : Spans i j d)

omit [NeZero a] [NeZero P.L] in
lemma mark_mem {Y : Finset (Site a)} (hi : At i u) (h : u Y 0 ≠ 0) : i ∈ Y :=
  by_contra fun hn => h (congrFun (hi _ hn) _)

include hi hu in
omit [NeZero P.L] in
lemma NormBound.price_nonneg : 0 ≤ b :=
  (sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _)).trans (hu.total hi)

include hc ha rt hi hu hd in
theorem markRatio_decay (hj : At j u) (n : ℕ) :
    2^d * ‖markRatio a A g m n u‖ ≤ b := by
  rw [markRatio_sum hc]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_sum fun Y _ => ?_).trans (hu.total hi)
  by_cases h : u Y 0 = 0
  · simp [h]
  have hy : Conn Adj Y := by_contra fun hh => h (congrFun (hu.2.1 _ hh) _)
  have ht := hd _ hy (mark_mem hi h) (mark_mem hj h)
  rw [norm_mul,mul_comm ‖u Y 0‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (pow_le_pow_right₀ one_le_two ht)
    (norm_terminal rt hc n ha Y) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [← mul_pow]; norm_num)) (norm_nonneg _)

include hc ha rt hi hj hu hv hd in
theorem pairRatio_decay (n : ℕ) :
    2^d * ‖pairRatio a A g m n u v - markRatio a A g m n u * markRatio a A g m n v‖ ≤
      clusterFactor P ε * (b*b') := by
  let E := fun X Y => v X 0 * u Y 0 * (link a A g m n X Y:ℂ)
  have he : pairRatio a A g m n u v - markRatio a A g m n u * markRatio a A g m n v =
      ∑ X, ∑ Y, E X Y := by
    rw [pairRatio_sum hc,markRatio_sum hc,markRatio_sum hc,Fintype.sum_prod_type,mul_comm (∑ X, u X 0 * (terminal a A g m n X:ℂ)),
      sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun Y _ => ?_
    by_cases h : Apart Adj X Y <;>
      simp only [separated,E,link,h,if_true,if_false,Complex.ofReal_sub,Complex.ofReal_mul,
        Complex.ofReal_zero] <;> ring!
  rw [he]
  have hp := (clusterFactor_pos P ε).le
  have h₀ := hu.price_nonneg hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu.total hi) (hv.total hj) (sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (norm_nonneg _)) h₀) hp)
  rw [mul_sum,mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  rw [mul_sum,sum_mul,mul_sum]
  refine sum_le_sum fun Y _ => ?_
  by_cases hX : v X 0 = 0
  · simp [E,hX]
  by_cases hY : u Y 0 = 0
  · simp [E,hY]
  have hx : Conn Adj X := by_contra fun hh => hX (congrFun (hv.2.1 _ hh) _)
  have hy : Conn Adj Y := by_contra fun hh => hY (congrFun (hu.2.1 _ hh) _)
  have h := link_bound hc ha rt (i := j) (j := i) (d := d)
    (fun _ hz hu hv => hd _ hz hv hu) hx hy (mark_mem hj hX) (mark_mem hi hY) n
  rw [pow_add] at h
  simp only [E,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [mul_comm (‖v X 0‖ * ‖u Y 0‖),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖v X 0‖ * ‖u Y 0‖)).trans_eq
    (by ring)

end
end ConformalPhi4.Volume
