import ConformalQFT.BridgePassOrbit
import ConformalQFT.BridgePassFactors
import ConformalQFT.BridgePassCounter
import ConformalQFT.BridgePassRun

/-!
# Fixed-depth limit of the ordinary continuous recursion (§4.6)

`trajectory_limit` gives the limit in the reference box. For `pass`,
the shell is arbitrary and fixed. Every finite offset of the input
trajectory has the same limit. The shell law is constant, while the
initial translation converges on each finite block set.
-/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh.Quotient.Ordinary (Factors Counters Loc PatchWeak)
open scoped Mesh
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] BMS.finiteStep Mesh.Quotient.Ordinary.corner

theorem pass {ρ : Mollifier R3} {N : NoiseBasis ρ} (P : Plan N) (hb : Volume.Boosted P 81) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D : DCutoff} (A : D.Dynamics P ε), Volume.Room A →
    ∀ (J : A.S.rg.Shell) (x : ℕ → A.S.rg.Point) (v : A.S.rg.Point),
    Trajectory A J x → Tendsto (fun n => A.S.rg.size (x n-v)) atTop (𝓝 0) →
    ∀ {B : Finset Blk} (f : Test), IsPoly P.L 0 B → HasCompactSupport f →
    (∀ z ∈ tsupport f, Mesh.Quotient.Located B z) →
    ∀ (H : ℕ → Sm) (V : Sm), (∀ X : Finset Blk,
      Tendsto (fun n => restrictSmooth 6 (by decide) X (H n)) atTop
        (𝓝 (restrictSmooth 6 (by decide) X V))) →
    let r := fun n => plain A (fun _ => J) (fun i => x (n+i)) B f (H n)
    (∀ i (X : Finset Blk), Volume.Level X →
      Mesh.Quotient.Ordinary.OnMark P.κ X (fun n => (r n i).2 X)) →
    ∀ i, Tendsto (fun n => (r n i).1) atTop
      (𝓝 (Mesh.Quotient.Ordinary.continuousRun P.L ε J.D.cov J.M.P
        (A.S.rg.input v) B f V i).1) := by
  filter_upwards [Pass.moments hb] with ε hm D A hA J x v hx hv B f _hd hf hl H V hH
  intro r hg i
  let α := fluctuationStrength P.L ε P.κ'
  have ha : 0 < α := Pass.strength_pos P ε
  let U := fun n => layers A (fun _ => J) (fun j => x (n+j))
  let W := layer A J v
  let _ : ∀ n j, IsProbabilityMeasure (U n j).P := fun _ _ => J.M.probability
  let _ : IsProbabilityMeasure W.P := J.M.probability
  have hw (j) : PatchWeak (fun n => (U n j).P) W.P := fun _ => tendsto_const_nhds
  have hμ (j) : Mesh.Quotient.Ordinary.Moments P.κ α (fun n => (U n j).P) := hm J.D J.M
  have ht (j : ℕ) : Tendsto (fun n => A.S.rg.size (x (n+j)-v)) atTop (𝓝 0) :=
    hv.comp (tendsto_add_atTop_nat j)
  have hfac (j) : Factors P.κ α (fun n => U n j) W :=
    Pass.factors A J hA.small ha (y := fun n => x (n+j))
      (fun n => (hx (n+j)).1.trans (by norm_num)) (ht j)
  have hct (j) : Counters P.L (fun n => U n j) W :=
    Pass.counters A J (y := fun n => x (n+j)) (ht j)
  exact (Pass.run_limit (u := U) (v := W) P.odd P.κp ha ε hw hμ hfac hct
    (Agree.located hf hl) (show Loc H V from hH) hg i).1

end
end ConformalQFT.Lattice.Bridge
