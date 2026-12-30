import ConformalPhi4.WardBlockPatch
import ConformalPhi4.WardBlockTransition

/-! The derivative of the actual periodic shell and extraction on
each fixed polymer agrees with the new autonomous tangent. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
variable {p : A.S.rg.Point} (hp : A.S.rg.Adm (A.S.rg.input p)) {φ : Sm}
    (ha : 29 ≤ a) (hφ : φ ∈ periodicSet a)

variable (hc : A.Critical g m) (k : ℕ) (x : A.Tangent)

def layerPath (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (t : ℝ) :=
  A.S.rg.vary (A.path g m k) (t • x)

lemma layerPath_zero (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) :
    layerPath A g m k x 0 = A.path g m k := by rw [layerPath,zero_smul,RG.vary_zero]

include hc in
lemma layerPath_adm :
    ∀ᶠ t in 𝓝 (0:ℝ), A.S.rg.Adm (A.S.rg.input (layerPath A g m k x t)) ∧
      FiniteKernel (A.S.rg.input (layerPath A g m k x t)).w := by
  have hlim : Tendsto (fun t : ℝ => ‖t‖ * ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id.norm.mul_const ‖x‖ : Continuous fun t : ℝ => ‖t‖ * ‖x‖).tendsto 0)
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with t ht
  have hh : ‖t • x‖ ≤ 1/8 := by erw [norm_smul]; exact ht
  refine ⟨A.S.rg.input_adm A.budget.box (RG.vary_small
    (show A.S.rg.size (A.path g m k) ≤ 1/4 from hc.1 k) hh),?_⟩
  change FiniteKernel (toWeighted ((A.path g m k).2.2.2 + 0).val)
  rw [add_zero]
  exact hc.finite k

include hc in
theorem layerPath_derivative (hX : Level X) (φ : Sm) :
    HasDerivAt (fun t => stateActivity A X φ (A.J.flow.f (layerPath A g m k x t)))
      (evalData A (dotK A g m (k+1) (hc.tangent k x)) X φ) 0 := by
  let y := hc.tangent k x
  let v := evalData A (dotK A g m (k+1) y) X φ
  have h₀ : HasDerivAt (fun t => variedActivity A g m (k+1) φ y t X) v ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact hc.varied_activity_deriv (k+1) φ y hX
  let G (w) := variedActivity A g m (k+1) φ w 1 X
  have hl : HasDerivAt (fun t : ℝ => G (t • y)) v 0 := by
    refine h₀.comp_ofReal.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (activity_one A g m (k+1) φ _ X).symm.trans (activity_line A g m (k+1) φ _ t X)
  have hd : RG.DAt (RG.increment A.J (A.path g m k)) (hc.variation k).map :=
    (hc.derivative k).sub_const _
  have h₂ := pullback_line hd (RG.increment_zero _ _) x (activity_smooth A g m (k+1) φ X)
    (c := v) hl
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [layerPath,← RG.step_increment]
  have he : A.J.flow.f (A.path g m k) = A.path g m (k+1) :=
    (Function.iterate_succ_apply' ..).symm
  rw [he]
  exact activity_one A g m (k+1) φ _ X

variable [NeZero P.L]
def updateAt (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (t : ℝ) :=
  patchedOutput A g m k (layerPath A g m k x t)

def updatedVelocity (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) : Sequence :=
  fun a _ Y ψ => deriv (fun t => updateAt A g m k x t a Y ψ) 0

lemma updateAt_zero (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) :
    updateAt A g m k x 0 a = torusK A g m (k+1) a := by
  rw [updateAt,layerPath_zero,output_start]

include hc in
theorem updated_local (hX : Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ ψ ∈ periodicSet a,
      HasDerivAt (fun t => updateAt A g m k x t a (project a X) ψ)
        (evalData A (dotK A g m (k+1) (hc.tangent k x)) X ψ) 0 := by
  filter_upwards [patched_local hc k hX] with a hh _ ψ hψ
  refine (layerPath_derivative hc k x hX ψ).congr_of_eventuallyEq ?_
  filter_upwards [layerPath_adm hc k x] with t ht
  exact hh _ ht.1 ht.2 ψ hψ

include hc in
theorem updated_agrees :
    Agrees A (updatedVelocity A g m k x) (dotK A g m (k+1) (hc.tangent k x)) := by
  intro Y hY
  filter_upwards [updated_local hc k x hY] with a h _ ψ hψ using (h ψ hψ).deriv

include hc in
theorem updated_lift (h : ∃ b, ∀ᶠ a : ℕ in atTop, ∀ [NeZero a],
    NormBound A P.κ (updatedVelocity A g m k x a) b) :
    DerivativeLift A g m (k+1) (hc.tangent k x) (updatedVelocity A g m k x) :=
  ⟨updated_agrees hc k x,h⟩

end
end ConformalPhi4.Volume
