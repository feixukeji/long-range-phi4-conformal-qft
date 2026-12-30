import ConformalPhi4.WardBulkMixed
import ConformalPhi4.WardBulkScalar

/-! The derivative of the real, relabelled bulk remainder in the
original mixed norm, along arbitrary physical perturbations. -/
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

namespace Shell
variable {a b c d : s.Point}

lemma four_relabel (ha : s.Adm (s.input a)) (hb : s.Adm (s.input b))
    (hc : s.Adm (s.input c)) (hd : s.Adm (s.input d)) :
    let R := ((J.out a).R-(J.out b).R)-((J.out c).R-(J.out d).R)
    ENNReal.ofReal ‖(J.update a-J.update b)-(J.update c-J.update d)‖ =
      max (s.E * s.F₁ R) (s.Z₁ R) := by
  intro R
  let V := remainderSpace (hσ := s.hσ) s.L 1 s.h s.κ s.t
  have hR : R ∈ V := V.sub_mem (V.sub_mem (J.rem_out ha) (J.rem_out hb))
    (V.sub_mem (J.rem_out hc) (J.rem_out hd))
  apply s.rem_relabel hR
  change ((J.update a).val-(J.update b).val)-((J.update c).val-(J.update d).val) = _
  rw [J.update_val ha,J.update_val hb,J.update_val hc,J.update_val hd]
  funext Y φ
  by_cases hy : IsPoly s.L 0 Y <;> simp [relabelRemainder,hy,R]

include hu B h₁ in
theorem update_first :
    ‖J.update (s.vary u x) - J.update u‖ ≤ 4*s.goalR*‖x‖ := by
  by_cases hn : x = 0
  · subst x; erw [vary_zero,sub_self,norm_zero,norm_zero,mul_zero]
  let v := s.vary u x
  have he : s.size (v-u) = ‖x‖ :=
    (congrArg s.size (add_sub_cancel_left u (s.physical x))).trans (s.physical_norm x)
  have hd := (norm_pos_iff.mpr hn).trans_eq he.symm
  have hd' := he.trans_le (h₁.trans (by norm_num : (1/8:ℝ) ≤ 1/2))
  have ha := s.input_adm B.box (hu.trans (by norm_num))
  have hb : s.Adm (s.input v) := s.input_adm B.box (vary_small hu h₁)
  have hj : JetLine s.L 1 (s.size (v-u)) (fun z => (J.step (s.line u (v-u) z)).R) := by
    refine ⟨?_,?_,?_⟩
    · rw [line_zero]; exact (J.rem_out ha).smooth
    · rw [line_one]; exact (J.rem_out hb).smooth
    intro Y hY φ j h jv
    exact ((J.H.stepAnalytic (1/64) (s.input u) (s.direction (v-u)) J.v
      (by norm_num) (by norm_num) J.hv).2.2 Y hY φ j h jv).differentiableOn.mono
        (disk_in B.box hu _)
  have h := RCost.difference (s := s) hd hd' s.goal_pos.le hj
    (fun z hz => J.rem_bd B.toRemBudget u (v-u) z (by
      change ‖z‖ * s.size (v-u) < 3/2 at hz; linarith only [hu,hz]))
  rw [line_zero,line_one,he] at h
  have := s.goal_pos
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  exact (J.norm_update_sub ha hb).trans_le (max_le h.1 h.2)

include hu B in
lemma update_increments :
    MixedIncrements (fun x : s.Tangent => J.update (s.vary u x)) (1/8) (256*s.goalR) (4*s.goalR) := by
  have := s.goal_pos
  refine increments_of_ne (by norm_num) (by positivity) (fun x hx _ => ?_) (fun x y hx hy hn hn' => ?_)
  · erw [vary_zero]
    exact update_first hu J B hx
  have h := R_mixed hu J B hx hy hn hn'
  obtain ⟨a,b,c,d⟩ := corner_four u x y
  dsimp only at h
  rw [a,b,c,d] at h
  have h₀ : s.Adm (s.input (s.vary u 0)) := by
    rw [vary_zero]; exact s.input_adm B.box (hu.trans (by norm_num))
  have h₁ := J.four_relabel (s.input_adm B.box (vary_add_small hu hx hy))
    (s.input_adm B.box (vary_small hu hy)) (s.input_adm B.box (vary_small hu hx)) h₀
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  exact h₁.trans_le (max_le h.1 h.2)

include hu B in
theorem update_derivative (hs : s.Traces) :
    ∃ d : DMap s.Tangent s.Rem, DAt (fun x => J.update (s.vary u x)) d ∧
      ∀ x, ‖d x‖ ≤ 4*s.goalR*‖x‖ := by
  letI : NormComplete s.Rem := hs.complete
  exact (update_increments hu J B).derivative

end Shell
end
end ConformalPhi4.BMS.RG
