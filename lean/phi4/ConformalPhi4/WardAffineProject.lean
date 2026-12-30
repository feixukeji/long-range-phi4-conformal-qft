import ConformalPhi4.WardSpatialScale
import ConformalPhi4.WardJetContraction

/-! Point and affine projection operators. Their direction bounds do not
involve the Sobolev embedding constant used to prove continuity. -/
open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution InnerProductSpace ENNReal
namespace ConformalPhi4.BMS.Spatial
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (φ : Field σ hσ X) (x : X)
open Finset
variable {z : E3} (hz : z ∈ cube x.val.pos)
local notation "V" => Field σ hσ X
local notation "p" => directionNorm σ hσ X

def evaluation (B : TraceBound σ hσ X) (a : Low) : V →L[ℝ] ℝ :=
  (atPoint x a z hz).mkContinuous B.choose fun φ =>
    (trace_le_direction φ x a hz).trans (B.choose_spec.2 φ)

def constantMap (B : TraceBound σ hσ X) : V →L[ℝ] V :=
  (evaluation x hz B (zeroIndex 2)).smulRight (one σ hσ X)

def slopeMap (B : TraceBound σ hσ X) : V →L[ℝ] V :=
  ∑ j, (evaluation x hz B (first j)).smulRight (axis σ hσ X z j)

def approx (B : TraceBound σ hσ X) (full : Bool) : V →L[ℝ] V :=
  constantMap x hz B + if full then slopeMap x hz B else 0

variable (B : TraceBound σ hσ X) (full : Bool)

theorem constant_apply : constantMap x hz B φ = point x hz φ := rfl
theorem slope_apply : slopeMap x hz B φ = linear x hz φ := by
  rw [slopeMap,_root_.sum_apply]
  rfl

theorem approx_apply : approx x hz B full φ = if full then affine x hz φ else point x hz φ := by
  cases full <;> simp [approx,affine,constant_apply,slope_apply]

theorem approx_one : approx x hz B full (one σ hσ X) = one σ hσ X := by
  rw [approx_apply]
  simp [affine,linear,point,dual_one,grad_one]

theorem approx_axis (j : Fin 3) :
    approx x hz B full (axis σ hσ X z j) = if full then axis σ hσ X z j else 0 := by
  rw [approx_apply]
  simp [affine,linear,point,dual_axis,grad_axis,ite_smul]

theorem constant_le : p (point x hz φ) ≤ p φ := by
  rw [point,map_smul_eq_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) one_bound).trans (trace_le_direction φ x _ hz)

variable (ho : Odd L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)

include ho hx h8 in
theorem slope_le : p (linear x hz φ) ≤ 45 * p φ := by
  let F (j) := atPoint x (first j) z hz φ • axis σ hσ X z j
  have hF (j) : p (F j) ≤ p φ * 15 := by
    unfold F
    rw [map_smul_eq_mul,Real.norm_eq_abs]
    exact mul_le_mul (trace_le_direction φ x _ hz) (axis_bound x ho hx h8 hz j)
      (apply_nonneg _ _) (apply_nonneg _ _)
  change p (∑ j, F j) ≤ _
  rw [Fin.sum_univ_three]
  exact ((map_add_le_add _ _ _).trans (add_le_add
    ((map_add_le_add _ _ _).trans (add_le_add (hF 0) (hF 1))) (hF 2))).trans_eq (by ring)

include ho hx h8 in
theorem approx_le : p (approx x hz B full φ) ≤ 46 * p φ := by
  rw [approx_apply]
  split
  · exact ((map_add_le_add _ _ _).trans (add_le_add (constant_le φ x hz)
      (slope_le φ x hz ho hx h8))).trans_eq (by ring)
  · exact (constant_le φ x hz).trans (le_mul_of_one_le_left (apply_nonneg _ _) (by norm_num))

def gain (full : Bool) (L : ℕ) (d : ℝ) : ℝ :=
  if full then 2025 * (L:ℝ)^(-(3*d)) else 90 * (L:ℝ)^(-(d+1))

def Centered (full : Bool) (L : ℕ) (x : Blk) : Prop :=
  full = true → ∀ j, x.pos j = L * (up (L := L) x).pos j

variable {d : ℝ} (hl : 180 ≤ L) (hd : 7/10 ≤ d) (hd' : d ≤ 3/4)

include ho hd in
theorem cube_gain : ((L:ℝ)^(-d))^3 ≤ gain full L d := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  rw [← Real.rpow_mul_natCast hp.le]
  unfold gain
  split <;> refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
    <;> exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)

include ho hx h8 hl hd' in
theorem approx_error (hm : Centered full L x.val) {Z : Finset Blk}
    (hu : ∀ y ∈ X, up (L := L) y ∈ Z) (v : Field σ hσ Z)
    (hv : directionNorm σ hσ Z v ≤ 1) :
    let ψ := shrinkField ho d hu v
    p (ψ - approx x hz B full ψ) ≤ gain full L d := by
  intro ψ
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  rw [approx_apply,gain]
  split_ifs with e
  · refine (affine_gain x ho hl hx h8 hu hz d v hv (hm e)).trans ?_
    rw [inv_pow,← Real.rpow_natCast (L:ℝ) 2,← Real.rpow_neg hp.le,
      mul_left_comm,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1
      (by push_cast; linarith)) (by positivity)
  · refine (point_gain x ho hl hx h8 hu hz d v hv).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_neg_one,← Real.rpow_add hp]
    congr 2; ring

end
end ConformalPhi4.BMS.Spatial
