import ConformalPhi4.WardOddMean
import ConformalPhi4.WardCalibratedFamily

/-! §6.2 for the same projected trajectory used in the local estimates.
Neither the probe nor its spectral margin depends on the cutoff. -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (BC Gf Jf KK XX V1 v1)
set_option maxHeartbeats 1500000
variable {D : DCutoff} {Δ g μ c : ℝ} {L n m q M : ℕ}
  {C : Sm} {j χ : E3 → ℝ} {γ : Measure Sm} {f : Test}
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε : ℝ} {A : D.Dynamics P ε} {B C' : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C' B}
open Dynamics BMS
open Dynamics.Initial (probeMean)

open Dynamics.Frame FSp
variable (ready : ResponseReady D N A g μ) (hg : 0 < g) (ctx : F.Context U)

include ready hg ctx in
theorem odd_ibp (hf : HasCompactSupport f) : OddIBP A g μ f hf := by
  obtain ⟨room,rt,he,hs,hi,h₆⟩ := ready
  obtain ⟨_,h⟩ := one_laplace_bound hs hg ctx hf
  have hf' : HasCompactSupport (⇑(f+f)) := by simpa using line_cs hf hf 1
  obtain ⟨K,hK⟩ := one_laplace_bound hs hg ctx hf'
  let b := chooseBox f hf
  have ht : BoundedTest b.R b.M f := b.bounded
  choose u hu using fun n q => (ctx.cuts n 1 q).exists
  choose v hv using fun n => volume_limit hs F.critical hg (hu n)
  intro w hw
  refine ⟨fun n => response (v n) f f,fun n => variance D (scalingDimension ε) P.L n 1 f,
    K+1 + varianceCost D b.M (testMass b.R b.M),fun n => ?_,fun n => ?_⟩
  · obtain ⟨hp,_,hexp,hl,_⟩ := hv n
    have h₀ : 1 ≤ Abstract.lap (v n) f := (h n _ (hu n)).1.trans_eq (hl f hf).symm
    have h₁ := odd_response_bound hexp hf h₀
    rw [hl _ hf'] at h₁
    exact add_le_add (h₁.trans (add_le_add (hK n _ (hu n)).2 le_rfl))
      (variance_bound D (dim_lower A) P.L1 (dim_upper A) hf ht.mass ht.sup n 1)
  · choose Γ hΓ using fun q => D.exists_gaussian (scalingDimension ε) P.odd.pos (n+1) q
    have hlim := ibp_volume hΓ (hu n) hg hf h₆
    have heq := tendsto_nhds_unique ((hv n).2.2.2.2 f f hf hf) hlim
    refine heq.trans ?_
    refine congrArg (fun t => variance D (scalingDimension ε) P.L n 1 f - ((P.L:ℝ)^(3-(scalingDimension ε)))^n*t) ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg (probeMean A f n x * ·)
      (slope_at room rt he F.critical hs hi hg hΓ ctx b.bounded b.radius w hw x).symm

end
end ConformalPhi4.Limit
