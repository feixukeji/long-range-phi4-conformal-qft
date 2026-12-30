import ConformalQFT.TwistRootWeights
import ConformalQFT.TwistRootStability

/-! Uniform one-step estimate. The covariance and kernel control constant
is fixed first. We take the fluctuation coefficient equal to `κ`. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Pol Activities Local fibreLoss diskRate)
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 5600
set_option Elab.async false
attribute [local irreducible] Dg QEstimate.count BMS.Order.Readout.count BMS.Order.Stability.rcount
  Volume.fibreLoss System.run Shell.covariance Shell.fluctuation FSp.clos meshPotential

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {A κ : ℝ}

include hr hB hF in
theorem readout_uniform (hA : 1 ≤ A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ T > (0:ℝ), ∀ {L : ℕ} (ho : Odd L) {ε : ℝ}
      (he : ε ∈ Ioc (0:ℝ) (1/5)) (c : ℝ),
      let S := actual hs hn ho he κ c
      (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m k, scales S g k A → inStage S g m k A →
      ∀ X, IsPoly S.L 0 X → X.card ≤ 8 → ∀ i, ‖readout S g m k X i‖ ≤ T*(S.stage g k).x^(11/4-ηB) := by
  obtain ⟨κ₀,hκ₀,hread⟩ := probe_bound hs hr hB hF hn 10 6 (by decide) (by decide) (by decide)
  refine ⟨κ₀,hκ₀,fun κ hκ => ?_⟩
  obtain ⟨K₀,hK₀,hprobe⟩ := hread κ hκ κ ⟨hκ.1,le_rfl⟩
  have hp := zero_lt_one.trans_le hA
  let T := BMS.Order.Readout.allowance A K₀ A
  have hT : 0 < T := BMS.Order.Readout.allowance_pos hp hK₀ hp
  refine ⟨T,hT,?_⟩
  intro L ho ε he c S hc g m k h hu
  have hcouple := couplings h hu hc
  have hcoef := hprobe ho.pos he k hp hcouple.scaled hp h.cp h.dp (h.ref ho.pos)
    h.ratio (S.run g m k) hcouple.gnorm hcouple.mnorm hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
  exact (alpha_bounds ho.pos he.1 h.dp hT (a := readout S g m k) (η := ηB) hcoef).2.2

include hr hB hF in
theorem uniform_step (hA : 1 ≤ A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ),
    ∀ L : ℕ, 180 ≤ L → ∀ ho : Odd L, ∃ P > (0:ℝ), ∃ r > (0:ℝ), ∃ x₀ > (0:ℝ),
    ∀ {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (c : ℝ), c ≤ c₀ →
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m, S.Tuned g m → ∀ k,
    let s := S.stage g k
    scales S g k A → inStage S g m k A → s.x ≤ x₀ → 1 < r*s.x⁻¹ →
    ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    let U := torus hs S g m k (ha.mul S.odd)
    ∀ u : Pol (a*S.L) ℝ, (∀ Y, JetBd s.h κ Y (U Y) (u Y)) → (∀ Y, 0 ≤ u Y) →
    ∀ X, JetBd s.h κ X (torus hs S g m (k+1) ha X)
      (Volume.stepCost a S.L (fibreLoss S.L) (P*s.x^(1/4:ℝ)) (diskRate (r*s.x⁻¹)) u X) := by
  obtain ⟨κ₁,hκ₁,hread⟩ := readout_uniform hs hr hB hF hn hA
  let κ₂ := (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose
  have hκ₂ : 0 < κ₂ :=
    (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose_spec.1
  refine ⟨min κ₁ (κ₂/27),by positivity,fun κ hk => ?_⟩
  have hp := hk.1
  have hk' : 27*κ ∈ Ioc 0 κ₂ :=
    ⟨by positivity,(le_div_iff₀' (by norm_num : (0:ℝ) < 27)).mp (hk.2.trans (min_le_right ..))⟩
  obtain ⟨T,hT,hcoef⟩ := hread κ ⟨hp,hk.2.trans (min_le_left ..)⟩
  obtain ⟨c₀,hc₀,hw⟩ := weights_uniform hA hp
  refine ⟨c₀,hc₀,fun L hl ho => ?_⟩
  obtain ⟨P,hP,x₁,hx₁,hb⟩ := hw L ho.pos
  obtain ⟨r,hR,x₂,hx₂,hst⟩ := stability_uniform hA hT hp L
  refine ⟨P,hP,r,hR,min x₁ x₂,lt_min hx₁ hx₂,?_⟩
  intro ε he c hcc S inst hc g m hu k s h hbox hx hrad a _ ha hsize U u hjet hu' X
  obtain ⟨hv,hp'⟩ := hb S rfl rfl hcc hc g m k h hbox (hx.trans (min_le_left ..))
  have hh := hcoef ho he c hc g m k h hbox
  obtain ⟨hd,hz⟩ := hst S rfl rfl hc g m k h hbox (hx.trans (min_le_right ..)) hh
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  let γ := boxNoise hs F (power ε) ha ho k
  have ht (z : Site) : MeasurePreserving (shiftSmooth (Volume.offset z)) (S.P k) (S.P k) :=
    noise_shift hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k z
  have hγ : ∀ᵐ ζ ∂γ, twistedField (↑(a*L):ℝ) ζ := by
    rw [Nat.cast_mul]
    exact box_twisted ha ho hs F (power ε) k
  have hi := full_integral hs hr hB hF hn he ha ho hl (by omega) k hk'
  have hx' : 0 < s.x := h.dp
  rw [torus]
  exact output_jet (γ := γ) k hsize ht hu he h.hp hp (by positivity : 0 ≤ P*s.x^(1/4:ℝ))
    hrad hγ hi hv hp' hd hz (torus_local S g m k hs (ha.mul S.odd)) hjet hu' X

end
end ConformalQFT.Lattice.Mesh.Quotient
