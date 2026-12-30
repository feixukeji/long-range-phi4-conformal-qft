import ConformalQFT.TwistRootOrbit

/-! Uniform rooted estimates for unmarked activities on the twisted torus.

`torus_local` gives measurability on the full smooth field space. On the
twisted subspace `torus_short` uses the pinned lift, while `uniform_step`
integrates all admissible families on the quotient. `orbit_roots` combines
these estimates using the current reference coupling at each depth. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] Dg QEstimate.count BMS.Order.Readout.count BMS.Order.Stability.rcount
  Volume.fibreLoss System.run Shell.covariance Shell.fluctuation FSp.clos meshPotential

theorem torus_roots {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) {H : ℝ} (hH : 1 ≤ H) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∀ᶠ L : ℕ in atTop, ∀ ho : Odd L, ∃ C > (0:ℝ), ∃ G₀ > (0:ℝ),
    ∀ G ∈ Ioc 0 G₀, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ he : ε ∈ Ioc (0:ℝ) (1/5),
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    (L:ℝ)^ε ≤ 4/3 → ∀ g ∈ Ioo 0 G,
    (∀ k, let s := S.stage g k
          s.Range G ∧ s.x/H ≤ s.e ∧ s.e ≤ H*s.x ∧ s.e ≤ 1) →
    ∀ m, S.Tuned g m → ∀ k : ℕ, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    let s := S.stage g k
    Roots L s.h s.t κ (torus hs S g m k ha) (C * s.x^(1/2:ℝ)) (C * s.x^2) := by
  -- The common interface records evenness of the stencil. The tuned
  -- trajectory already supplies the activity symmetries used below.
  have _ : Function.Even K := hK
  obtain ⟨A,hA,x₁,hx₁,hdom⟩ := domain hs hB hF hn hH
  obtain ⟨κ₀,hκ₀,hstep⟩ := uniform_step hs hr hB hF hn hA
  refine ⟨κ₀,hκ₀,fun κ hk => ?_⟩
  obtain ⟨c₁,hc₁,hstep'⟩ := hstep κ hk
  obtain ⟨c₂,hc₂,hbulk⟩ := bulk_uniform hA hk.1
  have hcap := (BMS.Order.Stability.cap_bounds 10 A).1
  refine ⟨min (min c₁ c₂) (BMS.Order.Stability.cap 10 A),by positivity,fun c hc => ?_⟩
  obtain ⟨hcc,hc₃⟩ := le_min_iff.mp hc.2
  obtain ⟨hc₁',hc₂'⟩ := le_min_iff.mp hcc
  filter_upwards [eventually_ge_atTop 180] with L hl ho
  obtain ⟨P,hP,r,hR,x₂,hx₂,hs'⟩ := hstep' L hl ho
  obtain ⟨D,hD,x₃,hx₃,hb⟩ := hbulk L ho.pos
  obtain ⟨x₄,hx₄,hsc⟩ := make_scales hc.1 hc₃ ho
  obtain ⟨x₅,hx₅,hready⟩ := ready_small L A D P hR
  let G₀ := min x₁ (min (min x₂ x₃) (min x₄ x₅))
  have hA' := zero_lt_one.trans_le hA
  refine ⟨D+((L:ℝ)^5)^28,by positivity,G₀,by unfold G₀; positivity,fun G hG => ?_⟩
  filter_upwards with ε he S inst hL g _ hx m hu
  obtain ⟨hcov,hbox⟩ := hdom ho he κ c
  have hbox' (k) : inStage S g m k A :=
    hbox G ⟨hG.1,hG.2.trans (min_le_left ..)⟩ g m hu k (hx k).1 (hx k).2.2.1
  have hlim (k) : (S.stage g k).x ≤ min (min x₂ x₃) (min x₄ x₅) :=
    (hx k).1.2.2.2.2.2.2.2.2.le.trans (hG.2.trans (min_le_right ..))
  have hx' (k) : 0 < (S.stage g k).x := (hx k).1.2.2.2.2.2.2.2.1
  have hc' (k) : scales S g k A := hsc _ ⟨hx' k,(hlim k).trans
    ((min_le_right ..).trans (min_le_left ..))⟩ ε he hL
  have hd (k) : Ready S.L A D P r (S.stage g k).x := hready _ ⟨hx' k,(hlim k).trans
    ((min_le_right ..).trans (min_le_right ..))⟩
  refine orbit_roots hs S (g := g) (m := m) hl hA' hD hP (fun k => (hx k).1) hc' hd ?_ ?_
  · intro k a _ ha hsize
    have h₃ := hb S rfl rfl hc₂' hcov g m k (hc' k) (hbox' k)
      ((hlim k).trans ((min_le_left ..).trans (min_le_right ..)))
    exact torus_short hs hB hF hn ho hl he hA' hD k ha hsize hu (hx k).1 (hbox' k) h₃.1 h₃.2
  intro k a _ ha hsize
  exact hs' he c hc₁' hcov g m hu k (hc' k) (hbox' k)
    ((hlim k).trans ((min_le_left ..).trans (min_le_left ..))) (hd k).1 ha hsize

end
end ConformalQFT.Lattice.Mesh.Quotient
