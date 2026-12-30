import ConformalPhi4.WardTraceFrame

/-! Dilation of a C² direction on a connected fine support. The point
estimate allows several coarse blocks and uses common traces at a contact. -/
open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution InnerProductSpace ENNReal
namespace ConformalPhi4.BMS.Spatial
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (φ : Field σ hσ X) (x : X)
open Finset ConformalPhi4.Lattice
variable {Z : Finset Blk} {z u : E3}
  (ho : Odd L) (hl : 180 ≤ L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
  (hu : ∀ l ∈ X, up (L := L) l ∈ Z) (hz : z ∈ cube x.val.pos) (d : ℝ)
  (v : Field σ hσ Z) (hv : directionNorm σ hσ Z v ≤ 1)

def point (φ : Field σ hσ X) := atPoint x (zeroIndex 2) z hz φ • one σ hσ X
def linear (φ : Field σ hσ X) :=
  ∑ j, atPoint x (first j) z hz φ • axis σ hσ X z j
def affine (φ : Field σ hσ X) := point x hz φ + linear x hz φ

lemma point_trace (y : X) (hy : u ∈ cube y.val.pos) :
    fieldTrace (point x hz φ) y (zeroIndex 2) u = fieldTrace φ x (zeroIndex 2) z := by
  change atPoint y (zeroIndex 2) u hy (point x hz φ) = _
  rw [point,map_smul,dual_one,smul_eq_mul,mul_one]; rfl

lemma point_grad (y : X) (hy : u ∈ cube y.val.pos) (j : Fin 3) :
    fieldTrace (point x hz φ) y (first j) u = 0 := by
  change atPoint y (first j) u hy (point x hz φ) = _
  rw [point,map_smul,grad_one,smul_zero]

lemma affine_trace (y : X) (hy : u ∈ cube y.val.pos) :
    fieldTrace (affine x hz φ) y (zeroIndex 2) u =
      fieldTrace φ x (zeroIndex 2) z + ∑ j, fieldTrace φ x (first j) z * (u j-z j) := by
  rw [affine,trace_sum _ _ y _ hy,point_trace φ x hz y hy]
  refine congrArg (_ + ·) ?_
  change atPoint y (zeroIndex 2) u hy (linear x hz φ) = _
  rw [linear,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul]
  refine congrArg (fieldTrace φ x (first j) z * ·) ?_
  change fieldTrace (restrictSmooth σ hσ X (crdF j (z j))) y (zeroIndex 2) u = _
  rw [trace_restrictSmooth _ _ _ hy,show (zeroIndex 2).val = 0 from rfl,pa_zero,crdF_apply]

lemma affine_grad (y : X) (hy : u ∈ cube y.val.pos) (j : Fin 3) :
    fieldTrace (affine x hz φ) y (first j) u = fieldTrace φ x (first j) z := by
  rw [affine,trace_sum _ _ y _ hy,point_grad φ x hz y hy,zero_add]
  change atPoint y (first j) u hy (linear x hz φ) = _
  have he (l) : atPoint y (first j) u hy (axis σ hσ X z l) = if j = l then 1 else 0 := by
    change fieldTrace (restrictSmooth σ hσ X (crdF l (z l))) y (first j) u = _
    rw [trace_restrictSmooth _ _ _ hy,first,pa_single,pd_crd,cst_apply]
  simp only [linear,map_sum,map_smul,he,smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq,
    mem_univ,if_true]
  rfl

lemma second_trace (y : X) (hy : u ∈ cube y.val.pos) (j k : Fin 3) :
    fieldTrace (point x hz φ) y (second j k) u = 0 ∧
    fieldTrace (affine x hz φ) y (second j k) u = 0 := by
  let a := atPoint (hσ := hσ) y (second j k) u hy
  have h₁ : a (one σ hσ X) = 0 := by
    change fieldTrace (restrictSmooth σ hσ X (cst 1)) y (second j k) u = 0
    rw [trace_restrictSmooth _ _ _ hy,pa_second,pd_cst,map_zero]; rfl
  have h₂ (l) : a (axis σ hσ X z l) = 0 := by
    change fieldTrace (restrictSmooth σ hσ X (crdF l (z l))) y (second j k) u = 0
    rw [trace_restrictSmooth _ _ _ hy,pa_second,pd_crd,pd_cst]; rfl
  change a (point x hz φ) = 0 ∧ a (affine x hz φ) = 0
  simp [affine,point,linear,h₁,h₂]

def parent (x : X) : Z := ⟨_,hu _ x.property⟩

local notation "S" => shrinkField ho d hu
local notation "aL" => ((L:ℝ)^(-d))
local notation "iL" => ((L:ℝ)⁻¹)

lemma shrink_value (y : X) (hy : u ∈ cube y.val.pos) :
    fieldTrace (S v) y (zeroIndex 2) u =
      aL * fieldTrace v (parent hu y) (zeroIndex 2) (iL • u) := by
  rw [trace_shrinkField ho hu d v y _ hy,show order (zeroIndex 2).val = 0 from rfl,
    Nat.cast_zero,sub_zero]
  rfl

lemma shrink_grad (y : X) (hy : u ∈ cube y.val.pos) (j : Fin 3) :
    fieldTrace (S v) y (first j) u =
      aL * iL * fieldTrace v (parent hu y) (first j) (iL • u) := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  rw [trace_shrinkField ho hu d v y _ hy,order_one,Nat.cast_one,Real.rpow_sub hp,Real.rpow_one,
    div_eq_mul_inv]
  rfl

include hv in
lemma shrink_second_le (y : X) (hy : u ∈ cube y.val.pos) (j k : Fin 3) :
    |fieldTrace (S v) y (second j k) u| ≤ aL * iL^2 := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  rw [trace_shrinkField ho hu d v y _ hy,order_two,Nat.cast_ofNat,Real.rpow_sub hp,Real.rpow_two,
    div_eq_mul_inv,← inv_pow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ aL*iL^2)]
  exact mul_le_of_le_one_right (by positivity)
    ((trace_le_direction v _ _ (shrink_cube ho y.val ⟨u,hy,rfl⟩)).trans hv)

include ho hx h8 hz in
lemma scaled_distance (y : X) (hy : u ∈ cube y.val.pos) :
    ‖iL • u - iL • z‖ ≤ iL * 15 := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ iL)]
  exact mul_le_mul_of_nonneg_left (point_distance ho hx h8 x.property y.property hz hy) (by positivity)

include hl hx h8 hz hv in
lemma scaled_values (y : X) (hy : u ∈ cube y.val.pos) :
    |fieldTrace (S v) y (zeroIndex 2) u - fieldTrace (S v) x (zeroIndex 2) z| ≤
      aL * (90 * iL) := by
  have ht (k) : |(parent hu y).val.pos k - (parent hu x).val.pos k| ≤ 1 :=
    par_near (by omega : (0:ℤ) < L)
      ((small_near ho.pos hx.1 h8 hx.2 x.property y.property k).trans (by omega))
  have hu' : iL • u ∈ cube (parent hu y).val.pos := shrink_cube ho y.val ⟨u,hy,rfl⟩
  have hz' : iL • z ∈ cube (parent hu x).val.pos := shrink_cube ho x.val ⟨z,hz,rfl⟩
  obtain ⟨w,hw,h₁,h₂⟩ := mid_pt ht hu' hz'
  have hd := scaled_distance x ho hx h8 hz y hy
  have hm (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ iL * 15) :
      3*directionNorm σ hσ Z v * r ≤ 3*1*(iL * 15) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) hr' hr (by norm_num)
  have hl₁ := (value_lip v (parent hu y) hu' hw.1).trans (hm _ (norm_nonneg _) (h₁.trans hd))
  have hl₂ := (value_lip v (parent hu x) hw.2 hz').trans (hm _ (norm_nonneg _) (h₂.trans hd))
  rw [(fieldHasTraces v).2 _ _ _ _ hw.1 hw.2] at hl₁
  rw [shrink_value ho hu d v y hy,shrink_value ho hu d v x hz,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ aL)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_sub_le _ (fieldTrace v (parent hu x) (zeroIndex 2) w) _).trans
    ((add_le_add hl₁ hl₂).trans_eq (by ring))


include hl hx h8 hv in
theorem point_gain :
    directionNorm σ hσ X (S v - point x hz (S v)) ≤ aL * (90 * iL) := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hr : 0 ≤ aL * (90*iL) := by positivity
  apply Seminorm.finset_sup_apply_le hr
  rintro ⟨y,a⟩ _
  apply (ContinuousMap.norm_le _ hr).mpr
  rintro ⟨u,h⟩
  change |fieldTrace (S v - point x hz (S v)) y a u| ≤ _
  rw [trace_sub y _ _ _ h]
  rcases low_cases a with rfl|⟨j,rfl⟩|⟨j,k,rfl⟩
  · rw [point_trace _ x hz y h]
    exact scaled_values x ho hl hx h8 hu hz d v hv y h
  · rw [point_grad _ x hz y h,sub_zero,shrink_grad ho hu d v y h,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ aL*iL)]
    have hm := (trace_le_direction v (parent hu y) (first j)
      (shrink_cube ho y.val ⟨u,h,rfl⟩)).trans hv
    refine (mul_le_of_le_one_right (by positivity) hm).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 90)) (by positivity)
  · rw [(second_trace _ x hz y h j k).1,sub_zero]
    refine (shrink_second_le ho hu d v hv y h j k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hL) (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

include ho hx h8 hz hv in
theorem linear_gain :
    directionNorm σ hσ X (linear x hz (S v)) ≤ aL * (45*iL) := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  unfold linear
  have hu₁ (f : Fin 3 → Field σ hσ X) : directionNorm σ hσ X (∑ j, f j) ≤ ∑ j, directionNorm σ hσ X (f j) := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    exact (map_add_le_add _ _ _).trans (add_le_add (map_add_le_add _ _ _) le_rfl)
  refine (hu₁ _).trans ?_
  refine le_trans (b := ∑ _j : Fin 3, aL*iL*15) (sum_le_sum fun j _ => ?_) ?_
  · rw [map_smul_eq_mul,Real.norm_eq_abs]
    have h₁ : |atPoint x (first j) z hz (S v)| ≤ aL * iL := by
      change |fieldTrace (S v) x (first j) z| ≤ _
      rw [shrink_grad ho hu d v x hz,abs_mul,abs_of_nonneg (by positivity : 0 ≤ aL*iL)]
      exact mul_le_of_le_one_right (by positivity) ((trace_le_direction v _ _
        (shrink_cube ho x.val ⟨z,hz,rfl⟩)).trans hv)
    exact mul_le_mul h₁ (axis_bound x ho hx h8 hz j) (apply_nonneg _ _) (by positivity)
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; exact le_of_eq (by ring)

include ho hl hx h8 hv in
theorem affine_gain (hmid : ∀ j, x.val.pos j = L * (up (L := L) x.val).pos j) :
    directionNorm σ hσ X (S v - affine x hz (S v)) ≤ aL * (2025 * iL^2) := by
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  have hr : 0 ≤ aL * (2025*iL^2) := by positivity
  apply Seminorm.finset_sup_apply_le hr
  rintro ⟨y,a⟩ _
  apply (ContinuousMap.norm_le _ hr).mpr
  rintro ⟨u,h⟩
  change |fieldTrace (S v - affine x hz (S v)) y a u| ≤ _
  rw [trace_sub y _ _ _ h]
  have he : parent hu y = parent hu x :=
    Subtype.ext (up_mid ho hl hx.2 hx.1 h8 x.property hmid y.property)
  have h₁ : iL • u ∈ cube (parent hu x).val.pos := by
    rw [← he]; exact shrink_cube ho y.val ⟨u,h,rfl⟩
  have h₂ : iL • z ∈ cube (parent hu x).val.pos := shrink_cube ho x.val ⟨z,hz,rfl⟩
  have hs := scaled_distance x ho hx h8 hz y h
  rcases low_cases a with rfl|⟨j,rfl⟩|⟨j,k,rfl⟩
  · rw [affine_trace _ x hz y h,shrink_value ho hu d v y h,shrink_value ho hu d v x hz,he]
    simp_rw [shrink_grad ho hu d v x hz]
    have hval := value_taylor v (parent hu x) h₁ h₂
    have hm := hval.trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num))
      (pow_le_pow_left₀ (norm_nonneg _) hs 2) (by positivity) (by norm_num))
    have ha := mul_le_mul_of_nonneg_left hm (show 0 ≤ aL by positivity)
    rw [← abs_of_nonneg (by positivity : 0 ≤ aL),← abs_mul] at ha
    rw [abs_of_nonneg (by positivity : 0 ≤ aL)] at ha
    refine le_trans (le_of_eq ?_) (ha.trans_eq (by ring))
    congr 1
    simp only [Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  · rw [affine_grad _ x hz y h,shrink_grad ho hu d v y h,shrink_grad ho hu d v x hz,
      he,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ aL*iL)]
    have hm := (first_lip v (parent hu x) j h₁ h₂).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hv (by norm_num)) hs (norm_nonneg _) (by norm_num))
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    have hq : 0 ≤ aL*iL^2 := by positivity
    linarith only [hq]
  · rw [(second_trace _ x hz y h j k).2,sub_zero]
    refine (shrink_second_le ho hu d v hv y h j k).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (by norm_num : (1:ℝ) ≤ 2025)) (by positivity)

end
end ConformalPhi4.BMS.Spatial
