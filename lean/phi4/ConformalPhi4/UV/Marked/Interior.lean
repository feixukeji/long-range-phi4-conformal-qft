import ConformalPhi4.UV.Marked.Ratio
import ConformalPhi4.UV.AuxiliaryLaw

/-! 内部协方差的几何。只需一个参数落在中心区，
另一个参数可以在停止区域外。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Finset
open scoped RealInnerProductSpace
attribute [local irreducible] Dg
variable {L j i : ℕ} {x y : E3}

lemma center_coord (hl : 180 ≤ L) (hi : i < j) (hx : ‖x‖ ≤ (L:ℝ)^(j-1))
    (k : Fin 3) : |(pointBlock i (((L:ℝ)^i)⁻¹ • x)).pos k| ≤ (11*(L:ℤ))^(j-(i+1)) := by
  have hl' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  let u := ((L:ℝ)^i)⁻¹ • x
  have hu : |u k| ≤ (L:ℝ)^(j-(i+1)) := by
    refine (norm_le_pi_norm u k).trans ?_
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀
      (pow_pos hl' i),← pow_add,show i+(j-(i+1))=j-1 by omega]
    exact hx
  have hv := abs_le.mp hu
  have he : |(pointBlock i u).pos k| ≤ (L:ℤ)^(j-(i+1)) := by
    change |⌊u k+1/2⌋| ≤ _
    rw [abs_le]
    constructor
    · rw [Int.le_floor]; push_cast; linarith [hv.1]
    rw [← Int.lt_add_one_iff,Int.floor_lt]; push_cast; linarith [hv.2]
  exact he.trans (pow_le_pow_left₀ (by omega) (by omega) _)

lemma center_near (ho : Odd L) (hl : 180 ≤ L) (hi : i < j) (hx : ‖x‖ ≤ (L:ℝ)^(j-1))
    {b : Blk} (hb : b.lev = i)
    (ht : Tch L (up (L := L) (pointBlock i (((L:ℝ)^i)⁻¹ • x))) (up (L := L) b)) :
    b ∈ mg L (boxes L j) i := by
  let p := (pointBlock i (((L:ℝ)^i)⁻¹ • x)).pos
  have h : Touch (par L p) (par L b.pos) := by
    rw [show b = ⟨i,b.pos⟩ from Blk.ext hb rfl] at ht
    exact (tch_same ho.pos (i+1) _ _).mp ht
  have hc : par L b.pos ∈ boxes L j (i+1) := by
    rw [boxes,if_pos (show i+1 ≤ j from hi)]
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
    let r : ℤ := (11*(L:ℤ))^(j-(i+1))
    have hr : 1 ≤ r := one_le_pow₀ (by omega)
    have hp : |p k| ≤ r := center_coord hl hi hx k
    have hq : 2*|p k - L * par L p k| ≤ (L:ℤ)-1 := par_bound ho _
    have hy : |(L:ℤ)*par L p k| ≤ |p k| + |p k - L * par L p k| := by
      simpa only [sub_sub_cancel] using abs_sub (p k) (p k - L * par L p k)
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg L)] at hy
    have hu : |par L p k| < r := by
      by_contra! hn
      have hL : (180:ℤ) ≤ L := by omega
      nlinarith [mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg L),
        mul_nonneg (show 0 ≤ (L:ℤ)-1 by omega) (show 0 ≤ r-1 by omega)]
    have hv : |par L p k - par L b.pos k| ≤ 1 := h k
    change |par L b.pos k| ≤ r
    rw [abs_le] at hv ⊢
    rw [abs_lt] at hu
    omega
  exact mem_mg.mpr ⟨hb,(boxes_levels ho hl j).child hc,hc⟩

lemma center_cells {F : Fld Sm L} (B : Bulk F) (ho : Odd L) (hl : 180 ≤ L)
    (hi : i < j) (hx : ‖x‖ ≤ (L:ℝ)^(j-1)) :
    (B.N i).nr (pointBlock i (((L:ℝ)^i)⁻¹ • x)) ⊆ B.cells (boxes L j) i := by
  classical
  intro a ha
  let b := pointBlock i (((L:ℝ)^i)⁻¹ • x)
  have hb : b ∈ (B.N i).bs a := ((B.N i).mem_nr _ _).mp ha
  have hs : (B.N i).bs a ⊆ mg L (boxes L j) i := fun u hu =>
    center_near ho hl hi hx ((B.N i).lev _ _ hu) ((B.N i).range a b hb u hu)
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨b,hs hb,ha⟩,hs⟩

variable (D : CD) (P : CPar) (ho : Odd L) (hl : 180 ≤ L)

def layerValue (D : CD) (L i : ℕ) (x : E3) :=
  (((L:ℝ)^i)^(-D.Δ))^2 * noiseGamma D L i (((L:ℝ)^i)⁻¹ • x)

lemma interior_moment (i : ℕ) (A : Finset Pos) (x y : E3)
    (hA : (Nz D P ho hl i).nr (pointBlock i (((L:ℝ)^i)⁻¹ • x)) ⊆ A) :
    let N := Nz D P ho hl i
    (∫ ω, (N.fs A ω : E3 → ℝ) x * (N.fs A ω : E3 → ℝ) y ∂N.P) = layerValue D L i (x-y) := by
  let r := (L:ℝ)^i
  have hr : 0 < r := pow_pos (by exact_mod_cast ho.pos) _
  refine (Nz_integral_eval_mul D P ho hl i A x y).trans ?_
  have hs := selectedNz_kernel_inner D P ho hl (i := i) rfl
    (mem_cb_pointBlock i (r⁻¹ • x)) (r⁻¹ • y) A hA
  dsimp only at hs
  simp only [show (L:ℝ)^i = r from rfl,smul_inv_smul₀ hr.ne'] at hs
  rw [hs,layerValue,Aux.scale_sq (show 0 < (L:ℝ)^i from hr),noiseGamma,← mul_assoc,
    ← Real.rpow_add (show 0 < (L:ℝ)^i from hr),neg_add_cancel,Real.rpow_zero,one_mul,smul_inv_smul₀ (show (L:ℝ)^i ≠ 0 from hr.ne')]
  refine setIntegral_congr_fun (CD.Tl_meas i) fun τ hτ => ?_
  have hp := CD.Tl_pos ho.pos hτ
  have hh := shellCovariance_slice D hp (x-y) 0
  simp only [sub_zero,zero_sub] at hh
  exact (shellCovariance_slice D hp x y).trans hh.symm

lemma layer_diagonal (i : ℕ) (A : Finset Pos) (x : E3) :
    let N := Nz D P ho hl i
    (∫ ω, (N.fs A ω : E3 → ℝ) x * (N.fs A ω : E3 → ℝ) x ∂N.P) ≤ layerValue D L i 0 := by
  let T : Finset Pos := (Nz D P ho hl i).nr (pointBlock i (((L:ℝ)^i)⁻¹ • x))
  let S := A ∪ T
  classical
  have hs := interior_moment D P ho hl i S x x (show T ⊆ S from subset_union_right)
  dsimp only at hs ⊢
  rw [sub_self] at hs
  rw [← hs,Nz_integral_eval_mul,Nz_integral_eval_mul]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => real_inner_self_nonneg

end
end ConformalPhi4.Flow.FC.UV.Marked
