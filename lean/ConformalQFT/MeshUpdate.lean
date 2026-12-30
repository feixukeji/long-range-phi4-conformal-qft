import ConformalQFT.MeshStep
import ConformalQFT.MeshNoiseSymmetry
import ConformalQFT.MeshProbeSymmetry

/-! Exact potential update for the interpolated shell. The symmetry of
the law is used only at integer translations and coordinate reflections.
The input field radius can change from one step to the next. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal ContDiff SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hK hr hB hF in
theorem potential_update (n σ : ℕ) (hn' : 9 ≤ n) (hσ : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ (L : ℕ) (ho : Odd L) (ε : ℝ)
      (he : ε ∈ Ioc (0:ℝ) (1/5)) (k : ℕ) (h : ℝ), 0 < h →
    ∀ (u : Input σ ((by decide : 2 ≤ 4).trans hσ)), RemainderSymmetry L 0 u.R →
    (∀ X, IsPoly L 0 X → ∃ R : BMS.Order.Activity n σ ((by decide : 2 ≤ 4).trans hσ) X,
      R.toFun = u.R X) →
    BMS.Order.globalFieldNorm n L 0 0 h κ u.R ≠ ⊤ →
    BMS.Order.globalZeroNorm n L 0 0 (referenceRadius L ε) u.R ≠ ⊤ →
    ∀ l : Blk, l.lev = 1 → ∀ φ : BMS.Field σ ((by decide : 2 ≤ 4).trans hσ) {l},
    let H := L^k
    let s := power ε
    let d := (3-2*s)/2
    let v := added F s L k
    let c := Shell.covariance F s d L (k+1) 0
    let P := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let a := probes u P ((L:ℝ)^(-(2*d))*c)
    let gL := scalePower L d 4 * u.g
    let mL := scalePower L d 2 * u.m
    let u' := meshStep F s ho k P u
    meshPotential (H*L) ∅ u'.g u'.m c φ = meshPotential (H*L) ∅ gL mL c φ -
      ∑ W ∈ sm L l, (meshExtract H L d c v gL a W φ - meshVacuum H L d c v gL a W l) := by
  obtain ⟨κ₀,hκ₀,ht⟩ := taylor_fluctuation hs hr hB hF hn n σ hσ hu
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk L ho ε he k h hh u hsym hreg hf hz l hl φ H s d v c P a gL mL u'
  have ht' := (ht κ hk κ ⟨hk.1,le_rfl⟩).choose_spec.2 L ε ho.pos he k 0
  let p := (by decide : 2 ≤ 4).trans hσ
  have reg (X : Finset Blk) (hp : IsPoly L 0 X) :
      Continuous (u.R X) ∧ ContDiff ℝ 9 (averagedR P (restrictSmooth σ p X) (u.R X)) := by
    obtain ⟨R,hR⟩ := hreg X hp
    have hf' := ne_top_of_le_ne_top hf (le_polymerNorm ho.pos (by norm_num : (0:ℝ) ≤ 0) hp
      (fun X => BMS.Order.fieldNorm n h κ (u.R X)))
    have hz' := ne_top_of_le_ne_top hz (le_polymerNorm ho.pos (by norm_num : (0:ℝ) ≤ 0) hp
      (fun X => BMS.Order.zeroFieldNorm n (referenceRadius L ε) (u.R X)))
    rw [← hR] at hf' hz' ⊢
    exact ⟨R.smooth.continuous,(ht' X hp R h hh
      (ENNReal.add_ne_top.mpr ⟨hz',ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf'⟩)).2.1.of_le
        (by exact_mod_cast hn')⟩
  have hL : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  refine potential_update_of_sums hB hF hn (power_interval he) ho k hl φ u.g u.m a ?_
  intro x hx
  have hlev : x.lev = 0 := Nat.succ.inj
    ((congrArg Blk.lev ((Bulk.kids_one ho hl).mp hx)).trans hl)
  exact probe_sums ho.pos P (noise_shift hs hn (power_interval he) hL k)
    (noise_reflect hs hn (power_interval he) hL hK k) u.R hsym
    (fun X h => (reg X h).1) (fun X h => (reg X h).2) u.g u.m _ hlev

end
end ConformalQFT.Lattice.Mesh
