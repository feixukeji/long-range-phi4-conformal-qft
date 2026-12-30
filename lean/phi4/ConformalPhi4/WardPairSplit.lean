import ConformalPhi4.WardPairDiagonal

/-! The two parity channels of the local merge, with the distance
gain kept outside all source factors. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 3200000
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

lemma component_add (u v : A.V x) :
    component odd (u+v) = component odd u + component odd v := by
  cases odd
  · exact map_add Anchored.even u v
  change (u+v)-even (u+v) = (u-even u)+(v-even v)
  rw [map_add]; abel

lemma component_smul (c : ℝ) (u : A.V x) :
    component odd (c • u) = c • component odd u := by
  cases odd
  · exact map_smul Anchored.even c u
  change c • u - even (c • u) = c • (u-even u)
  rw [map_smul,smul_sub]

lemma component_pair (odd : Bool) (u : A.V x) :
    component odd u + component (!odd) u = u := by
  cases odd <;> simp [component]

lemma component_field (u : A.V x) (v : A.V y) :
    Anchored.size (component odd (M.map u v)) ≤ a * Anchored.size u * Anchored.size v :=
  (component_size odd _).trans (M.field u v)

include R H hx hy hj ht hd Z in
theorem Ready.merge_same (u : A.V x) (v : A.V y) (hp : Parity A (sign odd) v.val) :
    Anchored.size (component odd (M.map u v)) ≤ a * Anchored.size (even u) * Anchored.size v +
      U.noisePrice * (Real.sqrt (sourcePrice N.K₁ t) * mass j) * (2:ℝ)^(-d/2) *
        Anchored.size u * Anchored.size v := by
  have hz := R.opposite_zero H hx hy Z odd (u-even u) v (NoiseMap.parity_odd _) hp
    (by ring)
  have he : component odd (M.map u v) =
      component odd (M.map (even u) v) + component odd (difference M Z (u-even u) v) := by
    have hq : component odd (difference M Z (u-even u) v) =
        component odd (M.map (u-even u) v) := by
      exact (component_sub odd (M.map (u-even u) v) (Z.map (u-even u) v)).trans
        (by rw [hz,sub_zero])
    have ht' : M.map u v = M.map (even u) v + M.map (u-even u) v := by
      have hs : even u + (u - even u) = u := by simp
      exact (congrArg (fun w => M.map w v) hs.symm).trans
        (congrArg (fun f : A.V y →ₗ[ℝ] A.V (parentMark P.L x) => f v)
          (map_add M.map (even u) (u - even u)))
    exact (congrArg (component odd) ht').trans ((component_add odd _ _).trans
      (congrArg (fun w => component odd (M.map (even u) v) + w) hq.symm))
  have hn := U.noise_pos
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  have hv := apply_nonneg Anchored.size v
  have ho : Anchored.size (u-even u) ≤ Anchored.size u := component_size true _
  apply (congrArg Anchored.size he).trans_le
  refine (map_add_le_add Anchored.size _ _).trans (add_le_add (component_field M odd _ _)
    ((component_size odd _).trans ((R.difference_size H hx hy hj ht hd M Z _ _).trans ?_)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho (by positivity)) hv

def increment (c : ℝ) (z u : A.V x) (v : A.V y) :=
  M.map u v + c • difference M Z z v

include R H hx hy hj ht hd in
theorem Ready.increment_same (c : ℝ) (z u : A.V x) (v : A.V y)
    (hz : Parity A 1 z.val) (hp : Parity A (sign odd) v.val) :
    Anchored.size (component odd (increment M Z c z u v)) ≤
      a * Anchored.size (even u) * Anchored.size v +
      U.noisePrice * (Real.sqrt (sourcePrice N.K₁ t) * mass j) * (2:ℝ)^(-d/2) *
        Anchored.size u * Anchored.size v +
      |c| * (U.noisePrice * (sourcePrice N.K₁ t * mass j^2) * (2:ℝ)^(-d/2) *
        Anchored.size z * Anchored.size v) := by
  unfold increment
  simp only [component_add,component_smul]
  refine (map_add_le_add Anchored.size _ _).trans (add_le_add
    (R.merge_same H hx hy hj ht hd M Z odd u v hp) ?_)
  rw [map_smul_eq_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (R.difference_same H hx hy hj ht hd M Z odd z v hz hp
    (one_mul _)) (abs_nonneg _)

include R H hx hy hj ht hd in
theorem Ready.increment_cross (c : ℝ) (z u : A.V x) (v : A.V y) :
    Anchored.size (component (!odd) (increment M Z c z u v)) ≤
      a * Anchored.size u * Anchored.size v +
      |c| * (U.noisePrice * (Real.sqrt (sourcePrice N.K₁ t) * mass j) * (2:ℝ)^(-d/2) *
        Anchored.size z * Anchored.size v) := by
  unfold increment
  simp only [component_add,component_smul]
  refine (map_add_le_add Anchored.size _ _).trans (add_le_add (component_field M _ _ _) ?_)
  rw [map_smul_eq_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((component_size _ _).trans
    (R.difference_size H hx hy hj ht hd M Z z v)) (abs_nonneg _)

end PairPlan
end
end ConformalPhi4.Volume
