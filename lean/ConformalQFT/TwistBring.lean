import ConformalQFT.TwistBringSum

/-! The one-mark B9 estimate on the twisted quotient. The source enters
once inside the integral; removing the single-polymer term leaves at
least one ordinary object. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  Volume.lifted FSp.clos

theorem bring {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) {A : ℝ} (hA : 1 ≤ A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ),
    ∀ L : ℕ, 180 ≤ L → ∀ ho : Odd L, ∃ P > (0:ℝ), ∃ x₀ > (0:ℝ),
    ∀ {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (c : ℝ), c ≤ c₀ →
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    (∀ j, CovBound (depth S j) A (C S j)) → ∀ g m, S.Tuned g m → ∀ k,
    let s := S.stage g k
    scales S g k A → inStage S g m k A → s.x ≤ x₀ →
    ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    let U := torus hs S g m k (ha.mul S.odd)
    ∀ δ ∈ Ioc (0:ℝ) 1, ∀ ρ ≥ (0:ℝ), ∀ p ≥ (0:ℝ), P*s.x^(1/4:ℝ) ≤ δ*p →
    ∀ (w : Volume.Pol (a*S.L) ℝ), (∀ Y, 0 ≤ w Y) → (∀ Y, JetBd s.h κ Y (U Y) (δ*w Y)) →
    ∀ W : Volume.Activities (a*S.L), Volume.Local W → Volume.Supported W →
    ∀ i, Volume.At i W → (∀ Y, JetBd s.h (2*κ) Y (W Y) (w Y)) →
    ∀ (j : Sm → ℂ), Measurable j →
    (∃ r, Volume.CubeBound (shell hs S k ha) r ∧ ∀ ζ, ‖j ζ‖ ≤ ρ*r ζ) →
    ∀ X, let v := Volume.fluctCost a S.L 12 p w X
    JetBd s.h κ X (ordinary hs S g m k ha X) (δ*v) ∧
    JetBd s.h κ X (response hs S g m k ha j W X) (ρ*v) ∧
    JetBd s.h κ X (response hs S g m k ha j W X - direct hs S g m k ha j W X) (δ*ρ*v) := by
  let κ₁ := (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose
  have hκ₁ : 0 < κ₁ :=
    (mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)).choose_spec.1
  refine ⟨κ₁/81,by positivity,fun κ hk => ?_⟩
  have hκ : 27*(3*κ) ∈ Ioc 0 κ₁ := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  obtain ⟨c₁,hc₁,hw⟩ := weights_uniform hA hk.1
  refine ⟨min c₁ (Gain.radiusCap hA),lt_min hc₁ (Gain.radiusCap_pos hA),fun L hl ho => ?_⟩
  obtain ⟨P,hP,x₁,hx₁,hb⟩ := hw L ho.pos
  refine ⟨P,hP,min x₁ (Gain.couplingCap hA),lt_min hx₁ (Gain.couplingCap_pos hA),?_⟩
  intro ε he c hcc S inst hc g m _ k s h hu hx a _ ha hsize U δ hδ ρ hρ p hp hcost
    w hnw hU W hm hsup i hi hW j hj hrj X
  obtain ⟨r,hcube,hj'⟩ := hrj
  have hchange := (hb S rfl rfl (hcc.trans (min_le_left ..)) hc g m k h hu
    (hx.trans (min_le_left ..))).2
  let _ : NeZero L := ⟨ho.pos.ne'⟩
  have hγ : ∀ᵐ ζ ∂shell hs S k ha, twistedField (↑(a*S.L):ℝ) ζ := by
    rw [Nat.cast_mul]
    exact box_twisted ha ho hs F (power ε) k
  refine sum_step hs S g m k ha he h.hp hk.1 hδ hp
    (fun l => (hchange l).trans (ENNReal.ofReal_le_ofReal hcost)) hγ ?_ ?_
    hnw hU hm hsup hi hW hρ hcube hj hj' X
  · intro Z Y hy ψ
    exact cube_integral hs hr hB hF hn he ha ho hl h.2.1 (by omega) k hκ hy ψ
  · intro Z Y hy φ f hφ hf
    exact free_bound hA hc h hu (hcc.trans (min_le_right ..)) (hx.trans (min_le_right ..)) hy hφ hf

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
