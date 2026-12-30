import ConformalPhi4.WardPairZero

/-! Bounds for the change of the bilinear map on the actual normed
spaces, before splitting the source into its two parity components. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

namespace PairPlan
open Source FluctuationLaw
variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  {x : Blk} (hx : x.lev = 0) (hy : y.lev = 0)
  (hK : values K = A.bulkInput g m n)
  {j : E3 → ℝ} (hj : Ward1.BC j) {t d : ℝ} (ht : mass j ≤ t)
  (hd : d = 0 ∨ BlockGap (cover P.L {x}) (cover P.L {y}) d)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise A.J.M.P r b)
open BMS.Projection (toFineLayer rename_apply)
open Anchored
variable {a a' : ℝ} (M : MergeMap A g m n j x y a) (Z : MergeMap A g m n 0 x y a')
  (odd : Bool)

def difference (M : MergeMap A g m n j x y a) (Z : MergeMap A g m n 0 x y a')
    (u : A.V x) (v : A.V y) := M.map u v - Z.map u v

lemma difference_val (u : A.V x) (v : A.V y) :
    (difference M Z u v).val = toFineLayer P.L (delta A g m n j u v) := by
  rw [difference,Submodule.coe_sub,M.formula,Z.formula,delta,map_sub]

include R H hx hy hj ht hd in
theorem Ready.difference_size (u : A.V x) (v : A.V y) :
    Anchored.size (difference M Z u v) ≤
      U.noisePrice * (Real.sqrt (sourcePrice N.K₁ t) * mass j) * (2:ℝ)^(-d/2) *
        Anchored.size u * Anchored.size v := by
  have hp := U.noise_pos
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  have hu := apply_nonneg Anchored.size u
  have hv := apply_nonneg Anchored.size v
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [(transferred (difference_val M Z u v)).1]
  exact (R.delta_bounds H hx hy hj ht hd n u v).1

include R H hx hy hj ht hd in
theorem Ready.difference_same {s q : ℂ} (u : A.V x) (v : A.V y)
    (hs : Parity A s u.val) (hq : Parity A q v.val) (he : s*q = sign odd) :
    Anchored.size (component odd (difference M Z u v)) ≤
      U.noisePrice * (sourcePrice N.K₁ t * mass j^2) * (2:ℝ)^(-d/2) *
        Anchored.size u * Anchored.size v := by
  have hp := U.noise_pos
  have hb : 0 < sourcePrice N.K₁ t := mul_pos (Real.exp_pos _) N.kp
  have hu := apply_nonneg Anchored.size u
  have hv := apply_nonneg Anchored.size v
  have hsq : (s*q)*(s*q) = 1 := by rw [he]; cases odd <;> simp [sign]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  have hf := component_transfer odd _ (difference_val M Z u v)
  rw [← he] at hf
  rw [(transferred hf).1]
  exact (R.delta_bounds H hx hy hj ht hd n u v).2 s q hsq hs hq

include R H hx hy in
theorem Ready.opposite_zero {s q : ℂ} (u : A.V x) (v : A.V y)
    (hs : Parity A s u.val) (hq : Parity A q v.val) (he : s*q = -sign odd) :
    component odd (Z.map u v) = 0 := by
  have hp := R.free_flip H hx hy u v hs hq n
  have hz : part A (sign odd) (merge A g m n 0 u.val v.val) = 0 := by
    funext X φ
    rw [part,hp,he]
    cases odd <;> simp [sign]
  apply Subtype.ext
  rw [component_transfer odd _ (Z.formula _ _),hz,map_zero]
  rfl

lemma component_sub (u v : A.V x) :
    component odd (u-v) = component odd u - component odd v := by
  cases odd
  · exact map_sub Anchored.even u v
  change (u-v)-even (u-v) = (u-even u)-(v-even v)
  rw [map_sub]; abel

end PairPlan
end
end ConformalPhi4.Volume
