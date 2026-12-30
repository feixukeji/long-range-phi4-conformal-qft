import ConformalQFT.MeshEven
import ConformalQFT.MeshReal
import ConformalQFT.MeshReflected
import ConformalQFT.MeshTranslated
import ConformalQFT.MeshProbeRule
import ConformalPhi4.UV.OrderLayer
import ConformalPhi4.BMSLayerSymmetry

/-! Return the coarse data to layer zero in normalized coordinates.
No field dilation is made in this identification. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.StepReg
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {n σ L : ℕ} {hσ : 2 ≤ σ}

def advance (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm) (u : Input σ hσ) :
    Input σ hσ :=
  let v := meshStep F s ho k P u
  {v with R := relabelRemainder L 0 1 v.R}

lemma advance_support (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u : Input σ hσ) : SupportedOnPolymers L 0 (advance F s ho k P u).R :=
  relabelRemainder_supported _

theorem advance_real (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u : Input σ hσ) (hs : SupportedOnPolymers L 0 u.R) (hu : u.IsReal L 0) :
    (advance F s ho k P u).IsReal L 0 := by
  obtain ⟨hg,hm,hw,hr⟩ := real_step F s ho k P u hs hu
  refine ⟨hg,hm,hw,fun X hx φ => ?_⟩
  simp only [advance,relabelRemainder,dif_pos hx]
  exact hr _ (isPoly_blockAtLayer ho.pos hx) _

theorem advance_norms (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ) (P : Measure Sm)
    (u : Input σ hσ) (h t κ : ℝ) :
    let R := (meshStep F s ho k P u).R
    let S := (advance F s ho k P u).R
    (∀ X, Reg n (R X)) →
    (∀ X, IsPoly L 0 X → Reg n (S X)) ∧
    BMS.Order.globalFieldNorm n L 0 0 h κ S = BMS.Order.globalFieldNorm n L 1 0 h κ R ∧
    BMS.Order.globalZeroNorm n L 0 0 t S = BMS.Order.globalZeroNorm n L 1 0 t R := by
  intro R S hreg
  have hd (X) (_ : IsPoly L 1 X) := (hreg X).smooth
  exact ⟨BMS.Order.relabelRemainder_regular ho.pos (fun X _ => hreg X),
    BMS.Order.relabelRemainder_globalFieldNorm ho.pos _ _ _ hd,
    BMS.Order.relabelRemainder_globalZeroNorm ho.pos _ _ hd⟩

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hK hr hB hF in
theorem advance_symmetry (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ {L : ℕ} (ho : Odd L) {ε d c A η : ℝ}
    (he : ε ∈ Ioc (0:ℝ) (1/5)), 0 < d → 0 < c →
    ∀ (k : ℕ) (u : Input σ hσ), Contour.InBox n L k A κ ε c d η u → RemainderSymmetry L 0 u.R →
    u.w = orbitKernel F (power ε) L k →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let v := advance F (power ε) ho k μ u
    RemainderSymmetry L 0 v.R ∧ v.w = orbitKernel F (power ε) L (k+1) := by
  obtain ⟨κ₀,hκ₀,H⟩ := rule_uniform (hσ := hσ) hs hK hr hB hF hn hn' hσ' hu
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk L ho ε d c A η he hd hc k u hbox hsym hw μ v
  have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  have hshift := noise_shift hs hn (power_interval he) hl k
  have hrefl := noise_reflect hs hn (power_interval he) hl hK k
  have hneg := Linear.noise_neg hs hn (power_interval he) hl k
  have hrule := H κ hk ho he hd hc k u hbox hsym
  have hsup := hbox.2.2.1
  have hv : RemainderSymmetry L 1 (meshStep F (power ε) ho k μ u).R := by
    refine ⟨fun Z _ => even_step F _ ho k μ hneg u hsup hsym Z,
      translated_step F _ ho k μ hshift u hsup hsym
        (fun X hx => (hbox.2.2.2.1 X hx).smooth.continuous),?_⟩
    intro Z hz i
    exact reflected_step F _ ho k μ i (hrefl i) u hsup hsym
      (by rw [hw]; exact orbit_reflect F _ _ k i) (hrule i) Z hz
  exact ⟨hv.relabel ho.pos,meshStep_kernel hB hF hn (power_interval he) ho k μ hw⟩

end
end ConformalQFT.Lattice.Mesh
