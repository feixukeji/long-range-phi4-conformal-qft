import ConformalPhi4.WardBlockDomination

/-! Dominated convergence over all sites reduces the problem to one fixed translated cell. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics Tiling Classical FSp
open BMS.Wick Dynamics.Frame
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g m C B} {ν : Law}
  {f : Test}
variable [NeZero P.L] (d : WardCase F U ν) (hf : HasCompactSupport f)

def WardCase.FixedSite (d : WardCase F U ν) :=
  ∀ (f : Test) (hf : HasCompactSupport f) (k i l : ℕ) (x : A.Tangent), ‖x‖ ≤ 1/10 →
    ∀ w, DerivativeLift A g m k x w → ∀ z : Volume.Grid,
      Tendsto (fun q => readSite A g m hf k i l x w q (reduce (sitePeriod P i l q) z)) atTop
        (𝓝 (d.rootForm hf k i l z (F.markMap k x)))

theorem WardCase.torus_of_fixed (h : d.FixedSite) : d.TorusLimit := by
  intro p hp k i l x hx w hw
  obtain ⟨b,hb,hu⟩ := d.uniform_site hp k i l x hx w hw
  exact site_limit (side_limit P i l) (readSite A g m hp k i l x w)
    (fun z => d.rootForm hp k i l z (F.markMap k x)) hb hu (h p hp k i l x hx w hw)

theorem WardCase.block_of_fixed (h : d.FixedSite) : BlockIdentity F d.data.gaussian :=
  d.block_of_step (d.step_of_torus (d.torus_of_fixed h))

end
end ConformalPhi4.Limit
