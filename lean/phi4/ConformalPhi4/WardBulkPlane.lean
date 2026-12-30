import ConformalPhi4.WardBulkComplete
import ConformalPhi4.WardBulkCriterion

/-! Complex planes through an actual trajectory. The two directions are
physical variations at fixed kernel, in box units, mass first. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}

abbrev Tangent (s : RG) := ℝ × ℝ × s.Rem

def physical (s : RG) : s.Tangent →ₗ[ℝ] s.Point where
  toFun x := (s.a*x.2.1,s.b*x.1,s.r • x.2.2,0)
  map_add' x y := by
    simp [mul_add]
    exact smul_add s.r x.2.2 y.2.2
  map_smul' t x := by simp [mul_left_comm,smul_comm s.r t]

lemma physical_norm (s : RG) (x : s.Tangent) : s.size (s.physical x) = ‖x‖ := by
  let y : ℝ × ℝ × s.Rem × realKernelSpace := (x.1,x.2.1,x.2.2,0)
  have e : s.physical x = toState s.a s.b s.r s.cw y := by
    simp [physical,toState,y]
  rw [e,size,boxNorm,← norm_ofState s.rp s.wp,ofState_toState s.ap.ne' s.bp.ne' s.rp.ne' s.wp.ne']
  simp [y,Prod.norm_def]

lemma size_add (s : RG) (u v : s.Point) : s.size (u+v) ≤ s.size u + s.size v := by
  have h : ofState s.a s.b s.r s.cw (u+v) =
      ofState s.a s.b s.r s.cw u + ofState s.a s.b s.r s.cw v := by
    simp [ofState,add_div,smul_add]
    exact smul_add s.r⁻¹ u.2.2.1 v.2.2.1
  simp only [size,boxNorm,← norm_ofState s.rp s.wp,h]
  exact norm_add_le (ofState s.a s.b s.r s.cw u) (ofState s.a s.b s.r s.cw v)

def plane (s : RG) (u : s.Point) (x y : s.Tangent) (z t : ℂ) :=
  affineInput (s.line u (s.physical y) t) (s.direction (s.physical x)) z

lemma plane_swap (s : RG) (u : s.Point) (x y : s.Tangent) (z t : ℂ) :
    s.plane u x y z t = s.plane u y x t z := by
  simp only [plane,line,affineInput]
  congr 1
  · ring
  · ring
  · apply weighted_ext
    change (s.input u).w.data + t • (s.direction _).w.data + z • (s.direction _).w.data =
      (s.input u).w.data + z • (s.direction _).w.data + t • (s.direction _).w.data
    abel
  funext; ring

lemma plane_as_line (s : RG) (u : s.Point) (x y : s.Tangent) (z t : ℂ) :
    s.plane u x y z t =
      s.line (u + s.physical (t.re • y + z.re • x)) (s.physical (t.im • y + z.im • x)) Complex.I := by
  have h (a b c : ℂ) :
      a + t*b + z*c =
      a + ((t.re:ℂ)*b + (z.re:ℂ)*c) + Complex.I*((t.im:ℂ)*b + (z.im:ℂ)*c) := by
    linear_combination b * (Complex.re_add_im t).symm + c * (Complex.re_add_im z).symm
  simp only [plane,line,affineInput]
  congr 1
  · simp [input,direction,physical]
    rw [h]; ring
  · simp [input,direction,physical]
    rw [h]; ring
  · apply weighted_ext
    change (s.input u).w.data + t • (s.direction (s.physical y)).w.data +
      z • (s.direction (s.physical x)).w.data = (s.input _).w.data + Complex.I • (s.direction _).w.data
    simp [input,direction,physical,toWeighted_data]
  funext X φ
  simp only [input,direction,map_add,map_smul,Prod.snd_add,Prod.snd_smul,Prod.fst_add,
    Prod.fst_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    Complex.real_smul,smul_eq_mul]
  exact h _ _ _

lemma line_real (s : RG) (u : s.Point) (x : s.Tangent) (t : ℝ) :
    s.line u (s.physical x) t = s.input (u + s.physical (t • x)) := by
  have he : (s.line u (s.physical x) t).w = (s.input (u + s.physical (t • x))).w := by
    apply weighted_ext
    change (s.input u).w.data + (t:ℂ) • (s.direction (s.physical x)).w.data = _
    simp [input,direction,physical,toWeighted_data]
  change StepInput.mk _ _ (s.line u (s.physical x) t).w _ = _
  rw [he]
  simp [input,direction,map_smul,add_assoc]
  funext X φ; rfl

variable {u : s.Point} {x y : s.Tangent} {z t : ℂ} (hu : s.size u ≤ 1/4)
  (hx : z ∈ lineDisk (4*‖x‖)) (hy : t ∈ lineDisk (4*‖y‖))

include hu hx hy in
theorem plane_size :
    s.size (u + s.physical (t.re • y + z.re • x)) +
      ‖Complex.I‖ * s.size (s.physical (t.im • y + z.im • x)) ≤ 2 := by
  rw [Complex.norm_I,one_mul,physical_norm]
  refine (add_le_add (s.size_add _ _) (norm_add_le _ _)).trans ?_
  rw [physical_norm]
  refine (add_le_add (add_le_add le_rfl (norm_add_le _ _)) le_rfl).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  change ‖z‖ * (4*‖x‖) < 3/2 at hx
  change ‖t‖ * (4*‖y‖) < 3/2 at hy
  linarith only [hu,hx,hy,mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm t) (norm_nonneg y),
    mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm t) (norm_nonneg y),
    mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg x),
    mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg x)]

include hu hx hy in
lemma plane_adm (B : s.Box) : s.Adm (s.plane u x y z t) := by
  rw [plane_as_line]
  exact s.line_adm B _ _ _ (plane_size hu hx hy)

end
end ConformalPhi4.BMS.RG
