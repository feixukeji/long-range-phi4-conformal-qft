import ConformalPhi4.WardMobileBox

/-! Coordinates centered at the point x use the translated test
z ↦ f(z+x), with box center −x and unchanged mass. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}

open ConformalPhi4.Lattice
variable {x : R3} {y : Blk} {i : ℕ}

open Dynamics
open FSp BMS.Reality
open scoped ContDiff

def recenter (f : Test) (hf : HasCompactSupport f) (x : R3) : Test :=
  (show HasCompactSupport (fun z : R3 => f (z+x)) from
    hf.comp_homeomorph (Homeomorph.addRight x)).toSchwartzMap
      ((f.smooth ⊤).comp (contDiff_id.add contDiff_const))

lemma recenter_apply (f : Test) (hf : HasCompactSupport f) (x z : R3) :
    recenter f hf x z = f (z+x) := rfl

lemma recenter_raw (f : Test) (hf : HasCompactSupport f) (x : R3) :
    raw (recenter f hf x) = shf (-x.ofLp) (raw f) := by
  apply Subtype.ext
  funext z
  rw [shf_apply,sub_neg_eq_add]
  change f (euclid z + x) = f (euclid (z+x.ofLp))
  rw [map_add euclid]; rfl

lemma recenter_mass (f : Test) (hf : HasCompactSupport f) (x : R3) :
    mass (recenter f hf x ∘ euclid) = mass (f ∘ euclid) := by
  have h : (recenter f hf x ∘ euclid) = fun z => (f ∘ euclid) (z+x.ofLp) := by
    funext z
    simp only [Function.comp_apply,recenter_apply,map_add]; rfl
  rw [h,mass,mass]
  exact integral_add_right_eq_self (fun z => |(f ∘ euclid) z|) x.ofLp

theorem recenter_test (hf : BoundedTest R M f) (x : R3) :
    TestAt (-x) R M (recenter f hf.compact x) := by
  refine ⟨closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall,
    hf.2.1,fun a ha z => ?_⟩
  · have ht := Metric.mem_closedBall.mp (hf.1 (subset_tsupport f
      (show f (z+x) ≠ 0 from hz)))
    rwa [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add,← dist_zero_right]
  rw [recenter_raw,pa_wd,pw_shf,shf_apply,← pa_wd]
  exact hf.2.2 a ha _

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
