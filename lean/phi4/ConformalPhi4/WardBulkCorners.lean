import ConformalPhi4.WardBulkAnalytic

/-! The four real points of the two-direction complex plane. -/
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

variable (h₁ : ‖x‖ ≤ 1/8) (h₂ : ‖y‖ ≤ 1/8) (hn : x ≠ 0) (hn' : y ≠ 0)

def vary (s : RG) (u : s.Point) (x : s.Tangent) := u + s.physical x

lemma vary_zero (s : RG) (u : s.Point) : s.vary u 0 = u := by
  rw [vary,map_zero,add_zero]

include hu h₁ in
lemma vary_small : s.size (s.vary u x) ≤ 1 := by
  refine (size_add s _ _).trans ?_
  rw [physical_norm]; linarith only [hu,h₁]

include hu h₁ h₂ in
lemma vary_add_small : s.size (s.vary u (x+y)) ≤ 1 := by
  refine (size_add s _ _).trans ?_
  rw [physical_norm]
  refine (add_le_add le_rfl (norm_add_le x y)).trans ?_
  linarith only [hu,h₁,h₂]

lemma corner_four (u : s.Point) (x y : s.Tangent) :
    s.plane u x y 1 1 = s.input (s.vary u (x+y)) ∧
    s.plane u x y 0 1 = s.input (s.vary u y) ∧
    s.plane u x y 1 0 = s.input (s.vary u x) ∧
    s.plane u x y 0 0 = s.input (s.vary u 0) := by
  have h := plane_corner u x y
  simpa only [Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,add_zero,zero_add,vary]
    using And.intro (h 1 1) (And.intro (h 0 1) (And.intro (h 1 0) (h 0 0)))

include h₁ h₂ hn hn' in
lemma scalar_mixed {b : ℝ} (hp : 0 ≤ b) (f : ℂ → ℂ → ℂ)
    (hf : ∀ t ∈ lineDisk (4*‖y‖), DifferentiableOn ℂ (fun z => f z t) (lineDisk (4*‖x‖)))
    (hg : ∀ z ∈ lineDisk (4*‖x‖), DifferentiableOn ℂ (f z) (lineDisk (4*‖y‖)))
    (hb : ∀ z ∈ lineDisk (4*‖x‖), ∀ t ∈ lineDisk (4*‖y‖), ‖f z t‖ ≤ b) :
    ‖(f 1 1 - f 0 1) - (f 1 0 - f 0 0)‖ ≤ 256*b*‖x‖*‖y‖ := by
  have hz := norm_pos_iff.mpr hn
  have ht := norm_pos_iff.mpr hn'
  have h (t) (ht : t ∈ lineDisk (4*‖y‖)) :=
    line_scalar_bound (by positivity : 0 < 4*‖x‖) (by linarith only [h₁]) hp
      (hf t ht) (fun z hz' => hb z hz' t ht)
  exact (line_scalar_bound (by positivity : 0 < 4*‖y‖) (by linarith only [h₂])
    (by positivity : 0 ≤ 4*b*(4*‖x‖)) ((hg 1 (one_disk h₁)).sub (hg 0 (zero_disk _))) h).trans_eq
      (by ring)

end
end ConformalPhi4.BMS.RG
