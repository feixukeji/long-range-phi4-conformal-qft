import ConformalPhi4.UV.Bulk.Potential
import ConformalPhi4.WardBulkKernel

/-! Q 的零阶差商在整个 Sobolev 空间上一致有界，包含任意混合方向。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Bilocal
open Spatial
variable {L i : ℕ} {X : Finset Blk} {x y : X} {p q : E3} {h d : ℝ}
local notation "V" => Space X
local notation "N" => directionNorm 6 (show 2 ≤ 6 by decide) X

lemma close_points (hL : 0 < L) (hx : IsPoly L i X) (ht : Tch L x.val y.val)
    (hp : p ∈ cube x.val.pos) (hq : q ∈ cube y.val.pos) (φ : V) :
    |fieldTrace φ x (zeroIndex 2) p - fieldTrace φ y (zeroIndex 2) q| ≤
      6 * N φ * ‖p-q‖ := by
  have ha : x.val = ⟨i,x.val.pos⟩ := Blk.ext (hx.2 _ x.property) rfl
  have hb : y.val = ⟨i,y.val.pos⟩ := Blk.ext (hx.2 _ y.property) rfl
  rw [ha,hb] at ht
  obtain ⟨z,⟨hz,hz'⟩,h₁,h₂⟩ := mid_pt ((tch_same hL _ _ _).mp ht) hp hq
  have hu := (fieldHasTraces φ).2 x y (zeroIndex 2) z hz hz'
  have hv := value_lip φ x hp hz
  rw [hu] at hv
  have hn : 0 ≤ 3 * N φ := mul_nonneg (by norm_num) (apply_nonneg _ _)
  exact (abs_sub_le _ _ _).trans ((add_le_add (hv.trans (mul_le_mul_of_nonneg_left h₁ hn))
    ((value_lip φ y hz' hq).trans (mul_le_mul_of_nonneg_left h₂ hn))).trans_eq (by ring))

def quotient (p q : E3) (φ : V) : ℂ :=
  (((fieldValue φ p - fieldValue φ q)/‖p-q‖:ℝ):ℂ)

lemma inside (hx : IsPoly L i X) (x : X) (hp : p ∈ cb x.val) (φ : V) :
    fieldValue φ p = fieldTrace φ x (zeroIndex 2) p := by
  rw [fieldValue,sum_eq_single_of_mem x (mem_univ _),Set.indicator_of_mem hp]
  intro b _ hn
  exact Set.indicator_of_notMem (fun hb => Set.disjoint_left.mp
    (FSp.cb_disj hx.2 b.property x.property (fun h => hn (Subtype.ext h))) hb hp) _

lemma quotient_bound (B : TraceBound 6 (by decide) X) (hL : 0 < L) (hx : IsPoly L i X)
    (ht : Tch L x.val y.val) (hp : p ∈ cb x.val) (hq : q ∈ cb y.val)
    (hr : 0 < ‖p-q‖) (hh : 1 ≤ h) (hd : 0 ≤ d) (φ : V) :
    Deg h d φ 1 (6*h) (quotient p q) (quotient p q) := by
  let T := Complex.ofRealCLM.comp (‖p-q‖⁻¹ • (evaluation x (cb_sub_cube hp) B (zeroIndex 2) -
    evaluation y (cb_sub_cube hq) B (zeroIndex 2)))
  have he : quotient (X := X) p q = T := by
    funext ψ
    rw [quotient,inside hx x hp,inside hx y hq,div_eq_inv_mul]
    rfl
  have ht' (ψ) : ‖T ψ‖ ≤ 6*N ψ := by
    rw [← show quotient p q ψ = T ψ from congrFun he ψ,quotient,inside hx x hp,inside hx y hq,
      Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact close_points hL hx ht (cb_sub_cube hp) (cb_sub_cube hq) ψ
  have h₀ := zero_lt_one.trans_le hh
  have H : Projection.LinearBudget h T (ENNReal.ofReal (6*h)) := by
    intro ψ u hu hv
    rw [← ENNReal.ofReal_mul h₀.le,← ENNReal.ofReal_mul hu.le]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      ((ht' ψ).trans (mul_le_mul_of_nonneg_left hv (by norm_num))) h₀.le).trans_eq (by ring))
  have hv : fieldJet h T φ ≤ ENNReal.ofReal (6*h*size φ^1) := by
    refine (H.jet φ).trans ?_
    rw [← ENNReal.ofReal_add (norm_nonneg _) (by positivity),pow_one,size]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [ht' φ,apply_nonneg N φ]
  have hu : Regular (quotient (X := X) p q) := by
    have h₁ := Projection.read_regular x (cb_sub_cube hp) B (zeroIndex 2)
    have h₂ := Projection.read_regular y (cb_sub_cube hq) B (zeroIndex 2)
    have e : quotient (X := X) p q = fun ψ =>
        (‖p-q‖:ℂ)⁻¹*(Projection.read x (cb_sub_cube hp) (zeroIndex 2) ψ -
          Projection.read y (cb_sub_cube hq) (zeroIndex 2) ψ) := by
      funext ψ
      rw [quotient,inside hx x hp,inside hx y hq,div_eq_inv_mul]
      push_cast; rfl
    rw [e]; exact (Regular.const _).mul (h₁.sub h₂)
  rw [← he] at hv
  refine ⟨h₀,hd,by positivity,⟨mul_nonneg (by positivity) (pow_nonneg (size_pos _).le _),
    hu,hu,hv,hv,?_⟩⟩
  rw [sub_self]; exact (fieldJet_const_le φ h 0).trans (by simp)

lemma inputs (B : TraceBound 6 (by decide) X) (hL : 0 < L) (hx : IsPoly L i X)
    {z : E3 × E3} (hz : z ∈ tX X) (hr : 0 < ‖z.1-z.2‖) (hh : 1 ≤ h) (hd : 0 ≤ d) (φ : V) :
    Deg h d φ 1 h (fun ψ => (fieldValue ψ z.1:ℂ)) (fun ψ => (fieldValue ψ z.1:ℂ)) ∧
    Deg h d φ 1 h (fun ψ => (fieldValue ψ z.2:ℂ)) (fun ψ => (fieldValue ψ z.2:ℂ)) ∧
    Deg h d φ 1 (6*h) (quotient z.1 z.2) (quotient z.1 z.2) := by
  obtain ⟨x,hx',y,hy,hp,hq,hu⟩ := hz
  refine ⟨?_,?_,quotient_bound B hL hx (x := ⟨x,hx'⟩) (y := ⟨y,hy⟩)
    (FSp.tch_pair hL hx.1 hx' hy hu) hp hq hr hh hd φ⟩
  · simp_rw [inside hx ⟨x,hx'⟩ hp]
    exact Deg.read B hh hd φ _ (cb_sub_cube hp) _
  · simp_rw [inside hx ⟨y,hy⟩ hq]
    exact Deg.read B hh hd φ _ (cb_sub_cube hq) _

end Bilocal

end
end ConformalPhi4.Flow.FC.UV.Bulk

