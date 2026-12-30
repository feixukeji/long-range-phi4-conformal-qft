import ConformalPhi4.WardBulkCorners

/-! Derivatives of the extracted scalar corrections. The first bound
uses the entire B14 disk and keeps its constant four. -/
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

/-- Use the mixed norm topology also in the continuous-linear-map type.
The underlying subtype carries a second, pointwise topology. -/
abbrev DMap (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := E →L[ℝ] V

abbrev DAt {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E → V) (d : DMap E V) := HasFDerivAt f d 0

lemma increments_of_ne {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r b M : ℝ} {f : E → V}
    (hr : 0 < r) (hb : 0 ≤ b)
    (h : ∀ x, ‖x‖ ≤ r → x ≠ 0 → ‖f x - f 0‖ ≤ M*‖x‖)
    (h' : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → x ≠ 0 → y ≠ 0 →
      ‖(f (x+y)-f y)-(f x-f 0)‖ ≤ b*‖x‖*‖y‖) :
    MixedIncrements f r b M := by
  refine ⟨hr,hb,fun x hx => ?_,fun x y hx hy => ?_⟩
  · by_cases hn : x = 0
    · simp [hn]
    exact h x hx hn
  by_cases hn : x = 0
  · simp [hn]
  by_cases hn' : y = 0
  · simp [hn']
  exact h' x y hx hy hn hn'

namespace Shell

variable (Q : s.Input → ℂ)
    (hQ : ∀ w, s.Adm w → ‖Q w‖ ≤ s.err)
    (hL : ∀ x : s.Tangent, DifferentiableOn ℂ
      (fun z => Q (s.line u (s.physical x) z)) (lineDisk (s.size (s.physical x))))
    (hP : ∀ (x y : s.Tangent) (t : ℂ), t ∈ lineDisk (4*‖y‖) →
      DifferentiableOn ℂ (fun z => Q (s.plane u x y z t)) (lineDisk (4*‖x‖)))

include hu hQ hL hP in
lemma correction_increments (hbox : s.Box) :
    MixedIncrements (fun x : s.Tangent => Q (s.input (s.vary u x))) (1/8) (256*s.err) (4*s.err) := by
  have ht := (norm_nonneg _).trans (hQ _ (s.input_adm hbox (hu.trans (by norm_num))))
  refine increments_of_ne (by norm_num) (by positivity) (fun x h hx => ?_) (fun x y h₁ h₂ hn hn' => ?_)
  · erw [vary_zero]
    have h₀ := (norm_pos_iff.mpr hx).trans_eq (s.physical_norm x).symm
    have h₁ := (s.physical_norm x).trans_le (h.trans (by norm_num : (1/8:ℝ) ≤ 1/2))
    have hz (z : ℂ) (hz : z ∈ lineDisk (s.size (s.physical x))) :=
      hQ _ (s.line_adm hbox u (s.physical x) z (by
        change ‖z‖ * s.size (s.physical x) < 3/2 at hz; linarith only [hu,hz]))
    have h₂ := line_scalar_bound h₀ h₁ ht (hL x) hz
    have he : s.line u (s.physical x) 1 = s.input (s.vary u x) := by
      simpa only [Complex.ofReal_one,one_smul,vary] using line_real s u x 1
    rw [s.line_zero,he,physical_norm] at h₂
    exact h₂
  let f (z t : ℂ) := Q (s.plane u x y z t)
  have hg (z : ℂ) (hz : z ∈ lineDisk (4*‖x‖)) : DifferentiableOn ℂ (f z) (lineDisk (4*‖y‖)) := by
    rw [show f z = fun t => Q (s.plane u y x t z) from
      funext fun t => congrArg Q (plane_swap s u x y z t)]
    exact hP y x z hz
  have h := scalar_mixed h₁ h₂ hn hn' ht f (hP x y) hg
    (fun _ hz _ ht' => hQ _ (plane_adm hu hz ht' hbox))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := corner_four u x y
  unfold f at h
  erw [h₁,h₂,h₃,h₄] at h
  exact h

include hu B in
theorem scalar_derivatives :
    ∃ dg dm : DMap s.Tangent ℂ,
      DAt (fun x => J.eg (s.input (s.vary u x))) dg ∧
      DAt (fun x => J.em (s.input (s.vary u x))) dm ∧
      (∀ x, ‖dg x‖ ≤ 4*s.err*‖x‖) ∧ ∀ x, ‖dm x‖ ≤ 4*s.err*‖x‖ := by
  have hg := correction_increments hu J.eg (fun _ h => (J.correction _ h).1)
    (fun x => (J.correction_diff B.box hu _).1)
    (fun x _ _ h => (plane_scalars hu h J B x).1) B.box
  have hm := correction_increments hu J.em (fun _ h => (J.correction _ h).2)
    (fun x => (J.correction_diff B.box hu _).2)
    (fun x _ _ h => (plane_scalars hu h J B x).2) B.box
  obtain ⟨a,ha,h₁⟩ := hg.derivative
  obtain ⟨b,hb,h₂⟩ := hm.derivative
  exact ⟨a,b,ha,hb,h₁,h₂⟩

end Shell
end
end ConformalPhi4.BMS.RG
