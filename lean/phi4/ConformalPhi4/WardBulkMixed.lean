import ConformalPhi4.WardBulkAnalytic

/-! Two Cauchy estimates in succession on the remainder. All
suprema and root sums are taken with the same radius on each slice. -/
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

lemma jet_subtract {d : ℝ} {V W : ℂ → RemainderData s.σ s.hσ}
    (hv : JetLine s.L 1 d V) (hw : JetLine s.L 1 d W)
    (hs : ∀ z ∈ lineDisk d, ∀ X, IsPoly s.L 1 X →
      ContDiff ℝ 9 (V z X) ∧ ContDiff ℝ 9 (W z X)) :
    JetLine s.L 1 d (fun z => V z-W z) := by
  refine ⟨fun X h => (hv.left X h).sub (hw.left X h),
    fun X h => (hv.right X h).sub (hw.right X h),?_⟩
  intro X hX φ j hj f
  refine ((hv.diff X hX φ j hj f).sub (hw.diff X hX φ j hj f)).congr ?_
  intro z hz
  rw [Pi.sub_apply,iteratedFDeriv_sub_apply
    ((hs z hz X hX).1.of_le (by exact_mod_cast hj)).contDiffAt
    ((hs z hz X hX).2.of_le (by exact_mod_cast hj)).contDiffAt]
  rfl

def RCost (s : RG) (M : ℝ) (R : RemainderData s.σ s.hσ) :=
  s.E * s.F₁ R ≤ ENNReal.ofReal M ∧ s.Z₁ R ≤ ENNReal.ofReal M

theorem RCost.difference {d M : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hm : 0 ≤ M)
    {R : ℂ → RemainderData s.σ s.hσ} (hj : JetLine s.L 1 d R)
    (h : ∀ z ∈ lineDisk d, s.RCost M (R z)) :
    s.RCost (4*M*d) (R 1 - R 0) := by
  have h₀ := hj.weighted 0 s.h s.κ s.t (E := s.E) ENNReal.ofReal_ne_top
  exact ⟨h₀.1.trans (probe_bound hd hd' hm fun z hz => (h z hz).1),
    h₀.2.trans (probe_bound hd hd' hm fun z hz => (h z hz).2)⟩


lemma mixed_bound {d e M : ℝ} (h₁ : 0 < d) (h₂ : 0 < e)
    (hd : d ≤ 1/2) (he : e ≤ 1/2) (hm : 0 ≤ M)
    (R : ℂ → ℂ → RemainderData s.σ s.hσ)
    (hl : ∀ z ∈ lineDisk d, JetLine s.L 1 e (R z))
    (hr : ∀ t ∈ lineDisk e, JetLine s.L 1 d (fun z => R z t))
    (hb₀ : ∀ z ∈ lineDisk d, ∀ t ∈ lineDisk e, s.RCost M (R z t)) :
    s.RCost (4*(4*M*d)*e) ((R 1 1 - R 0 1) - (R 1 0 - R 0 0)) := by
  have hone : 1 ∈ lineDisk d := by
    change ‖(1:ℂ)‖*d < 3/2; rw [norm_one]; linarith
  let W : ℂ → RemainderData s.σ s.hσ := fun t => R 1 t - R 0 t
  have hj : JetLine s.L 1 e W := jet_subtract (s := s) (V := R 1) (W := R 0) (d := e) (hl 1 hone) (hl 0 (zero_disk _))
    (fun t ht _ hX => ⟨(hr t ht).right _ hX,(hr t ht).left _ hX⟩)
  have h (t : ℂ) (ht : t ∈ lineDisk e) : s.RCost (4*M*d) (W t) :=
    RCost.difference (s := s) (R := fun z => R z t) h₁ hd hm (hr t ht) (fun z hz => hb₀ z hz t ht)
  exact RCost.difference (s := s) (R := W) h₂ he (by positivity : 0 ≤ 4*M*d) hj h

namespace Shell
include hu B h₁ h₂ hn hn' in
theorem R_mixed :
    let R := fun z t => (J.step (s.plane u x y z t)).R
    s.RCost (256*s.goalR*‖x‖*‖y‖) ((R 1 1 - R 0 1) - (R 1 0 - R 0 0)) := by
  intro R
  have hp := norm_pos_iff.mpr hn
  have hq := norm_pos_iff.mpr hn'
  have ha : 4*‖x‖ ≤ 1/2 := by linarith only [h₁]
  have hb : 4*‖y‖ ≤ 1/2 := by linarith only [h₂]
  rw [show 256*s.goalR*‖x‖*‖y‖ = 4*(4*s.goalR*(4*‖x‖))*(4*‖y‖) by ring]
  refine mixed_bound (s := s) (by positivity) (by positivity) ha hb s.goal_pos.le R ?_ (fun t ht => plane_jets hu ht J B x h₁)
    (fun z hz t ht => plane_R hu hz ht J B)
  intro z hz
  have he : R z = fun t => (J.step (s.plane u y x t z)).R :=
    funext fun t => congrArg (fun w => (J.step w).R) (plane_swap s u x y z t)
  rw [he]
  exact plane_jets hu hz J B y h₂

end Shell
end
end ConformalPhi4.BMS.RG
