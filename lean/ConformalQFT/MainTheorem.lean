import ConformalQFT.Reconstruction
import ConformalQFT.BridgeIdentification
import ConformalQFT.BridgePositive

/-! Theorems 1.1–1.3. The lattice coupling interval is fixed before
the small parameter is chosen. The three conclusions refer to the
same normalized law and the same correlation functions. -/
namespace ConformalQFT
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS
open scoped SchwartzMap Real FourierTransform
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option Elab.async false

namespace Lattice.Bridge

theorem critical_lattice {B : 𝓢(Shell.R4,ℝ)} {F : 𝓢(ℝ,ℝ)}
    (hpos : ∀ x, 0 ≤ B x) (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {D : DCutoff} {t : ℝ → ℝ} (hd : UV.Shape D t)
    (hcross : ∀ᶠ L : ℕ in atTop, ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ ht : 0 < t ε,
      ∃ γ, Shell.Gaussian (cross F (UV.bump D (t ε) ht) ε L) γ)
    {ρ : Mollifier R3} {M : NoiseBasis ρ} {μ : ℝ → ConformalQFT.Law} (hc : UV.Common D M μ) :
    ∃ e > (0:ℝ), LatticeStatement (fun ε => UV.amplify (t ε) (μ ε)) e := by
  obtain ⟨N,P,h81,G,hG,h⟩ := Bridge.select hpos hB hF hn hd hcross hc
  let _ : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨e,he,hε⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.and (pass P h81))
  refine ⟨e,he,G,hG,fun ε hε' => ?_⟩
  obtain ⟨⟨ht,A,m₀,T,hcrit,hlim,hest,hsmall,u,I,J,m,x,v,hu,hz,hext,hcov,hl,hb,hx,hv,hend⟩,
    hpass⟩ := hε hε'
  apply hend
  exact identify A hB hF hn hu hz hext hest (hpass A hest.2.2.1.toRoom)
    hd.nonzero hsmall hcrit hlim hcov hl hb hx hv

end Lattice.Bridge

/-- Joint statement with one choice of the family, moments and threshold. -/
theorem main : MainStatement := by
  obtain ⟨B,F,hpos,hrad,hB,hF,_,h₀,hn⟩ := Lattice.Shell.profile_exists
  obtain ⟨D,t,hd,hcross⟩ := Lattice.Shell.bridge_positive hpos hrad hB hF h₀ hn
  obtain ⟨ρ,M,μ,hμ⟩ := UV.reference_of_nine bmsEstimatesOrder9 hd.nonzero
  obtain ⟨S,e,he,hc,hi⟩ := reference_continuum hd hμ
  obtain ⟨a,ha,G,hG,hl⟩ := Lattice.Bridge.critical_lattice hpos hB hF hn hd hcross hμ
  have hb := lt_min hc.1 ha
  exact main_of_lattice hd hμ ((min_le_left ..).trans he) (hc.shrink hb (min_le_left ..))
    (fun ε hε => hi ε ⟨hε.1,hε.2.trans (min_le_left ..)⟩)
    ⟨G,hG,fun ε hε => hl ε ⟨hε.1,hε.2.trans (min_le_right ..)⟩⟩

/-- Theorem 1.1: reflection positivity for every affine hyperplane. -/
theorem theorem1_1 : ∃ ν S e, Continuum ν S e ∧ ReflectionStatement ν e := by
  obtain ⟨ν,S,e,hc,h,_⟩ := main
  exact ⟨ν,S,e,hc,h⟩

/-- Theorem 1.2: reconstruction, radial spectrum and the stress tensor obstruction. -/
theorem theorem1_2 : ∃ ν S e, Continuum ν S e ∧ ReconstructionStatement ν S e := by
  obtain ⟨ν,S,e,hc,_,h,_⟩ := main
  exact ⟨ν,S,e,hc,h⟩

/-- Theorem 1.3: the critical lattice model and convergence through all real scales. -/
theorem theorem1_3 : ∃ ν S e, Continuum ν S e ∧ LatticeStatement ν e := by
  obtain ⟨ν,S,e,hc,_,_,h⟩ := main
  exact ⟨ν,S,e,hc,h⟩

end ConformalQFT
