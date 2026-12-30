import ConformalPhi4.WardBulkPlane

/-! Separately analytic restrictions of B12 to two physical increments,
with bounds uniform on the whole pair of disks. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}
variable {u : s.Point} {x y : s.Tangent} {z t : ℂ} (hu : s.size u ≤ 1/4)
  (hx : z ∈ lineDisk (4*‖x‖)) (hy : t ∈ lineDisk (4*‖y‖))
variable {D K C : ℝ} (J : s.Shell) (B : s.Budget J.av D K C)


lemma plane_corner (u : s.Point) (x y : s.Tangent) (a b : ℝ) :
    s.plane u x y a b = s.input (u + s.physical (a • x + b • y)) := by
  unfold plane
  rw [line_real]
  change s.line (u + s.physical (b • y)) (s.physical x) a = _
  rw [line_real,map_add,add_comm (s.physical (a • x)),add_assoc]

lemma zero_disk (a : ℝ) : 0 ∈ lineDisk a := by
  change ‖(0:ℂ)‖ * a < 3/2; norm_num

lemma one_disk {x : s.Tangent} (h : ‖x‖ ≤ 1/8) : 1 ∈ lineDisk (4*‖x‖) := by
  change ‖(1:ℂ)‖ * (4*‖x‖) < 3/2
  rw [norm_one]; linarith

include hu hy in
lemma plane_disk (B : s.Box) :
    lineDisk (4*‖x‖) ⊆ interior {z : ℂ | s.Adm (s.plane u x y z t)} :=
  interior_maximal (fun _ hz => plane_adm hu hz hy B) (lineDisk_open _)

namespace Shell
include hu B

include hx hy in
lemma plane_smooth (hX : IsPoly s.L 1 X) :
    ContDiff ℝ 9 ((J.step (s.plane u x y z t)).R X) := by
  obtain ⟨v,hv⟩ := (J.H.stepRegularity (1/64) _ J.v (by norm_num) (by norm_num)
    (plane_adm hu hx hy B.box) J.hv).1 X hX
  exact hv ▸ v.smooth

include hy in
lemma plane_jets (x : s.Tangent) (h : ‖x‖ ≤ 1/8) :
    JetLine s.L 1 (4*‖x‖) (fun z => (J.step (s.plane u x y z t)).R) := by
  refine ⟨fun _ hX => plane_smooth hu (zero_disk _) hy J B hX,
    fun _ hX => plane_smooth hu (one_disk h) hy J B hX,?_⟩
  intro X hX φ j hj f
  have ha := (J.H.stepAnalytic (1/64) (s.line u (s.physical y) t) (s.direction (s.physical x))
    J.v (by norm_num) (by norm_num) J.hv).2.2 X hX φ j hj f
  exact ha.differentiableOn.mono (plane_disk hu hy B.box)

include hx hy in
theorem plane_R :
    s.E * s.F₁ (J.step (s.plane u x y z t)).R ≤ ENNReal.ofReal s.goalR ∧
    s.Z₁ (J.step (s.plane u x y z t)).R ≤ ENNReal.ofReal s.goalR := by
  rw [plane_as_line]
  exact J.rem_bd B.toRemBudget _ _ _ (plane_size hu hx hy)

include hy in
theorem plane_scalars (x : s.Tangent) :
    DifferentiableOn ℂ (fun z => J.eg (s.plane u x y z t)) (lineDisk (4*‖x‖)) ∧
    DifferentiableOn ℂ (fun z => J.em (s.plane u x y z t)) (lineDisk (4*‖x‖)) := by
  have h := J.H.stepAnalytic (1/64) (s.line u (s.physical y) t) (s.direction (s.physical x))
    J.v (by norm_num) (by norm_num) J.hv
  have hg : DifferentiableOn ℂ (fun z => (s.plane u x y z t).g) (lineDisk (4*‖x‖)) := by
    unfold plane affineInput; dsimp; fun_prop
  have hm : DifferentiableOn ℂ (fun z => (s.plane u x y z t).m) (lineDisk (4*‖x‖)) := by
    unfold plane affineInput; dsimp; fun_prop
  have hi := plane_disk (x := x) hu hy B.box
  exact ⟨((h.1.differentiableOn.mono hi).sub (hg.const_mul _)).add ((hg.pow 2).const_mul _),
    ((h.2.1.differentiableOn.mono hi).sub (hm.const_mul _)).add ((hg.pow 2).const_mul _)⟩

end Shell
end
end ConformalPhi4.BMS.RG
