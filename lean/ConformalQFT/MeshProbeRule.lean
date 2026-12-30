import ConformalQFT.MeshUpdate
import ConformalQFT.MeshDomain
import ConformalPhi4.WardMirrorJet

/-! Under a reflection precisely one of the three mixed probes changes
sign. This applies to the averaged remainder, even though the noise
law is only invariant under lattice translations. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Mirror
open scoped ENNReal SchwartzMap Real FourierTransform
open private probe_reflect line_transform from ConformalQFT.MeshProbeSymmetry
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

variable {L n σ : ℕ} {hσ : 2 ≤ σ} {P : Measure Sm} {X : Finset Blk} {i : Fin 3}
    {u : Input σ hσ}

lemma probe_rule (hp : MeasurePreserving (reflectSmooth i) P P)
    (hu : RemainderSymmetry L 0 u.R) (hx : IsPoly L 0 X)
    (hreg : Continuous (u.R (Mirror.mirror i X)))
    (ha : ContDiff ℝ 9 (averagedR P (restrictSmooth σ hσ X) (u.R X))) (b : ℝ) :
    JetRule i (probes u P b X) (probes u P b (Mirror.mirror i X)) := by
  let Y := Mirror.mirror i X
  have hdir {f g : Sm} (h : reflectSmooth i f = g) (j : ℕ) :
      iteratedDeriv j (fun t : ℝ => averagedR P (restrictSmooth σ hσ Y)
        (u.R Y) (t • restrictSmooth σ hσ Y g)) 0 =
      iteratedDeriv j (fun t : ℝ => averagedR P (restrictSmooth σ hσ X)
        (u.R X) (t • restrictSmooth σ hσ X f)) 0 :=
    congrArg (fun F : ℝ → ℂ => iteratedDeriv j F 0)
      (line_transform (R := u.R) hp (fun _ _ _ => by ext z; rfl)
        (fun φ => hu.reflection X hx i _ _ (Rel.smooth i X Y φ).related) hreg h)
  have hconst : reflectSmooth i (cst 1) = cst 1 := by ext z; rfl
  have hc := hdir hconst
  have hcard : Y.card = X.card := card_image_of_injective X (Mirror.inj i)
  change JetRule i _ (probes u P b Y)
  refine ⟨?_,?_,?_,?_⟩
  · simp only [probes,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).1
  · simp only [probes,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).2.1
  · simp only [probes,extractR,hcard,hc]; exact (scalar_eq _ _ _ _ _ _ _ _ _).2.2
  intro j
  split_ifs with he
  · subst j
    exact probe_reflect hu i hp hx hreg ha u.g u.m b
  have hb : bar Y j = bar X j := by
    rw [bar,bar,hcard]
    simp only [Y,Mirror.mirror,sum_image (Mirror.inj i).injOn,reflectBlock,if_neg he]
  have hf : reflectSmooth i (crdF j (bar X j)) = crdF j (bar Y j) := by
    ext z
    change reflectE i z j - bar X j = z j - bar Y j
    simp [reflectE_apply,hb,he]
  have hh : reflectSmooth i (cst 1 + crdF j (bar X j)) = cst 1 + crdF j (bar Y j) := by
    rw [← hf,← hconst]; ext z; rfl
  have h₁ := hdir hf 2
  have h₂ := hdir hh 2
  simp only [map_add] at h₂
  simp only [probes,extractR,Mirror.mixed,hcard,hc,h₁,h₂]

theorem orbit_reflect (F : ℝ → ℝ) (s L : ℝ) (k : ℕ) (i : Fin 3) (p : Fin 3) (z : Site) :
    orbitKernel F s L k p (reflectSite i z) = orbitKernel F s L k p z := by
  simp only [orbitKernel,accumulated,Shell.covariance,block_reflect]

open Set in
theorem rule_uniform {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ {L : ℕ} (ho : Odd L) {ε d c A η : ℝ}
    (he : ε ∈ Ioc (0:ℝ) (1/5)), 0 < d → 0 < c →
    ∀ (k : ℕ) (u : Input σ hσ), Contour.InBox n L k A κ ε c d η u → RemainderSymmetry L 0 u.R →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    ∀ i b X, IsPoly L 0 X → JetRule i (probes u μ b X) (probes u μ b (Mirror.mirror i X)) := by
  obtain ⟨κ₀,hκ₀,H⟩ := taylor_fluctuation hs hr hB hF hn n σ hσ' hu
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk L ho ε d c A η he hd hc k u hbox hsym μ i b X hx
  have hreg := hbox.2.2.2.1
  have hp := noise_reflect hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) hK k i
  refine probe_rule hp hsym hx (hreg _ ((Mirror.poly i).mpr hx)).smooth.continuous ?_ b
  obtain ⟨R,hR⟩ := hreg _ hx
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_polymerNorm ho.pos le_rfl hx _).trans hbox.2.2.2.2.1)
  have hz := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_polymerNorm ho.pos le_rfl hx _).trans hbox.2.2.2.2.2)
  rw [← hR] at hf hz ⊢
  have ht := (H κ hk κ ⟨hk.1,le_rfl⟩).choose_spec.2 L ε ho.pos he k 0 X hx R
    (activityRadius c d) (mul_pos hc (Real.rpow_pos_of_pos hd _))
    (ENNReal.add_ne_top.mpr ⟨hz,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩)
  exact ht.2.1.of_le (by exact_mod_cast hn')

end
end ConformalQFT.Lattice.Mesh
