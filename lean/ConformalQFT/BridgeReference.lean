import ConformalQFT.BridgeDifference
import ConformalPhi4.BMS.Normalized
import ConformalPhi4.UV.Family
import ConformalPhi4.UV.Prefix.Budget
import ConformalPhi4.UV.Prefix.Tuned

/-! The normalized reference law on a common block length. The plan
is fixed before ε, even when the amplitude and cutoff vary with ε. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {M : NoiseBasis σ} {D : DCutoff}
  {t : ℝ → ℝ} {μ : ℝ → ConformalQFT.Law}

theorem select_reference (hd : UV.Shape D t) (hc : UV.Common D M μ)
    (hu : ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε, (UV.bump D (t ε) ht).Uniform N)
    {p : Plan N → Prop}
    (hp : ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧
      Volume.Boosted P 27 ∧ Volume.Boosted P 81 ∧ p P) :
    ∃ P : Plan N, p P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ ht : 0 < t ε,
    let D' := UV.bump D (t ε) ht
    ∃ (A : D'.Dynamics P ε) (m : ℝ), A.Critical (D'.center P.L ε) m ∧
      D'.IsLimit (dim ε) (D'.center P.L ε) m P.L (UV.amplify (t ε) (μ ε)) ∧
      Volume.TerminalRoom A := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hp
  obtain ⟨Q,hl,U,hQ⟩ := hc L₀
  obtain ⟨P,hL,h27,h81,hP⟩ := hL₀ Q.L hl Q.odd
  have hx := UV.expansion_of_selected (D := D) (Q := Q) (U := U)
    (hQ.mono fun _ h => ⟨_,h⟩)
  obtain ⟨δ,hδ,hsmall⟩ := BMS.exists_small P.L (max (4*P.K) P.C) P.C P.L1.le
  refine ⟨P,hP,?_⟩
  filter_upwards [hQ,P.eventually_small,Ioc_mem_nhdsGT hδ,
    UV.scaled_limit hd hL h27 h81 hx,Volume.terminal_uniform h27]
    with ε hsel hε hδ' hscale hroom ht
  let D' := UV.bump D (t ε) ht
  let S : D'.Scale P ε := ⟨hu ε hε.range ht,hε⟩
  obtain ⟨J,hΓ,hC,hCp,hj⟩ := S.shell
  let A : D'.Dynamics P ε := ⟨S,J,hΓ,hC,hCp,hj,hsmall ε hδ'.1 hδ'.2⟩
  obtain ⟨B,hB,_⟩ := hsel
  obtain ⟨m,hm,hlim⟩ := hscale ht B A _ hB
  exact ⟨A,m,hm,hlim,hroom D' A⟩

theorem common_inputs (hd : UV.Shape D t) (hc : UV.Common D M μ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), let ν := UV.amplify (t ε) (μ ε)
    IsProbabilityMeasure ν ∧ IsScaleInvariantField (dim ε) ν ∧ NonGaussian ν ∧
      ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν := by
  obtain ⟨e,he,h⟩ := hc.normalizedPoints hd
  filter_upwards [Ioc_mem_nhdsGT he] with ε hε
  obtain ⟨_,hp,⟨hi,hn,_⟩,_,_,hexp⟩ := h ε hε
  exact ⟨hp,hi,hn,hexp⟩

theorem external_covariance {F : 𝓢(ℝ,ℝ)} {u : 𝓢(R3,ℝ)} {ε : ℝ}
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (hd : UV.Normalized D (dim ε))
    {P : Plan N} (A : D.Dynamics P ε) :
    ∀ x : R3, 1 < ‖x‖ → DCutoff.eval A.J.D.C x = low F (power ε) x := by
  intro x hx
  rw [DCutoff.eval,A.wick]
  exact (same_exterior hn he hu hz hd x hx).symm

end
end ConformalQFT.Lattice.Bridge
