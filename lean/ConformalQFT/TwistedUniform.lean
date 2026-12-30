import ConformalQFT.TwistedRun

/-! A common choice of parameters for every observation depth, period,
and source on a tuned trajectory. Only the comparison sequence depends
on the source bounds and the diameter of its support. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving Marks
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 7300
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  JetMass torus seed weights gas forward transfer principal principalUnit singleUnit
  Dg Volume.fibreLoss BMS.Order.Readout.count Volume.unitPrice

theorem uniform_comparison {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (hK : ∀ t, K (-t) = K t)
    (hz : ∀ z : ℤ, K z = if z = 0 then 1 else 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) {H : ℝ} (hH : 1 ≤ H)
    {q : ℕ} [NeZero q] (hq : Odd q) (hsize : 29 ≤ q) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ c ∈ Ioc 0 c₀,
    ∀ᶠ L : ℕ in atTop, ∀ ho : Odd L, ∃ G₀ > (0:ℝ),
    ∀ G ∈ Ioc 0 G₀, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ he : ε ∈ Ioc (0:ℝ) (1/5),
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    (L:ℝ)^ε ≤ 4/3 → ∀ g ∈ Ioo 0 G,
    (∀ k, let s := S.stage g k
          s.Range G ∧ s.x/H ≤ s.e ∧ s.e ≤ H*s.x ∧ s.e ≤ 1) →
    ∀ m, S.Tuned g m → Comparison hs S hq g m := by
  obtain ⟨A,hA,x₀,hx₀,hdom⟩ := domain hs hB hF hn hH
  obtain ⟨κ₁,h₁,hroot⟩ := torus_roots hs hK hr hB hF hn hH
  obtain ⟨κ₂,h₂,hlin⟩ := uniform_linear hs hr hB hF hn hA
  obtain ⟨κ₃,h₃,hgain⟩ := principal_gain hs hr hB hF hn hA
  obtain ⟨κ₄,h₄,hend⟩ := terminal_range hs hr hq hsize F hA
  let hreg := mesh_regulator hs hr hB hF hn (by decide : 2 ≤ 6) (by decide)
  let hpot := potential_update hs hK hr hB hF hn 10 6 (by decide) (by decide) (by decide)
  have h₅ := hreg.choose_spec.1
  have h₆ := hpot.choose_spec.1
  refine ⟨min (min κ₁ κ₂) (min (min κ₃ κ₄) (min (hreg.choose/81) hpot.choose)),
    by positivity,fun κ hk => ?_⟩
  have hκ := hk.2
  simp only [le_min_iff] at hκ
  obtain ⟨⟨hk₁,hk₂⟩,⟨hk₃,hk₄⟩,hk₅,hk₆⟩ := hκ
  obtain ⟨c₁,hc₁,hr₁⟩ := hroot κ ⟨hk.1,hk₁⟩
  obtain ⟨c₂,hc₂,hl₁⟩ := hlin κ ⟨hk.1,hk₂⟩
  obtain ⟨c₃,hc₃,hg₁⟩ := hgain κ ⟨hk.1,hk₃⟩
  obtain ⟨η,hη,hend'⟩ := hend κ ⟨hk.1,hk₄⟩
  have hcap := (BMS.Order.Stability.cap_bounds 10 A).1
  have hradius := Gain.radiusCap_pos hA
  refine ⟨min (min c₁ c₂) (min c₃ (min (BMS.Order.Stability.cap 10 A) (Gain.radiusCap hA))),
    by positivity,fun c hc => ?_⟩
  have hcc := hc.2
  simp only [le_min_iff] at hcc
  obtain ⟨⟨hc₁',hc₂'⟩,hc₃',hcap',hrad'⟩ := hcc
  filter_upwards [hr₁ c ⟨hc.1,hc₁'⟩,hg₁ c ⟨hc.1,hc₃'⟩,eventually_ge_atTop 65536]
    with L hr₂ hg₂ hL ho
  obtain ⟨D,_,x₁,hx₁,hr₃⟩ := hr₂ ho
  obtain ⟨θ,hθ,δ,hδ,hfee,hunit,x₂,hx₂,hl₂⟩ := hl₁ L hL ho
  obtain ⟨x₃,hx₃,hg₃⟩ := hg₂ ho
  obtain ⟨x₄,hx₄,hsc⟩ := make_scales hc.1 hcap' ho
  have hx₅ := Gain.couplingCap_pos hA
  have hx₆ := half_pos (lt_min one_pos hη)
  obtain ⟨x₇,hx₇,hsmall⟩ := shrink_window one_pos
    (lt_min (mul_pos hδ.1 hθ.1) hη) one_pos D 0 0
  let G₀ := min (min x₀ x₁) (min (min x₂ x₃)
    (min (min x₄ (Gain.couplingCap hA)) (min (min 1 η/2) x₇)))
  refine ⟨G₀,by unfold G₀; positivity,fun G hG => ?_⟩
  have hG' := hG.2
  simp only [G₀,le_min_iff] at hG'
  obtain ⟨⟨hG₀,hG₁⟩,⟨hG₂,hG₃⟩,⟨hG₄,hG₅⟩,hG₆,hG₇⟩ := hG'
  filter_upwards [hr₃ G ⟨hG.1,hG₁⟩] with ε hr₄ he S inst hpow g hg hst m hu
  obtain ⟨hcov,hbox⟩ := hdom ho he κ c
  have hst' (k) := (hst k).1
  have hx (k) : (S.stage g k).x ∈ Ioo 0 G := (hst' k).2.2.2.2.2.2.2
  have hh (k) : 0 < (S.stage g k).h := (hst' k).hpos
  have h (k) : scales S g k A := hsc _ ⟨(hx k).1,(hx k).2.le.trans hG₄⟩ ε he hpow
  have hbox' (k) : inStage S g m k A :=
    hbox G ⟨hG.1,hG₀⟩ g m hu k (hst' k) (hst k).2.2.1
  have hco := coordinates (S := S) (show 180 ≤ S.L by change 180 ≤ L; omega)
    h hbox' (fun k => (hx k).2.le.trans hG₆)
  have hD (k) : D*(S.stage g k).x^(1/2:ℝ) ≤ min (δ*θ) η := by
    simpa only [mul_one] using (hsmall _ ⟨(hx k).1,(hx k).2.le.trans hG₇⟩).2.2.2.1
  have hb := background_of_roots hs (S := S) hA hrad' hcov h hbox'
    (fun k => (hx k).2.le.trans hG₅) hη D hD (hr₄ he hpow g hg hst m hu)
  have hseed := all_seeds hs hk.1.le
    ((mul_le_of_le_one_right hδ.1.le hθ.2).trans hδ.2) hb
  obtain ⟨hgas,hvalue⟩ := identities hs hK hr hB hF hn he ho hL ⟨hk.1,hk₅⟩ ⟨hk.1,hk₆⟩
    hη (c := c) hu hh hco hb hseed
  refine comparison_of_bounds hs hL he hsize hk.1 hz
    (initial_variance S he F.continuous.measurable hn) hg.1 hh hgas hvalue hseed ?_
    (hend' S rfl rfl he hcov g m hu hco δ θ hb)
  refine Marks.step_bounds hs hr hB hF hn he ho hL ⟨hk.1,hk₅⟩ hθ hδ hfee hunit (c := c)
    hst' hb hseed ?_ ?_
  · intro k s a _ ha ha'
    exact hl₂ he c hc₂' hcov g m hu k (h k) (hbox' k) ((hx k).2.le.trans hG₂) ha ha'
      (fun _ hp => coarse hs hK hr hB hF hn he ho ⟨hk.1,hk₆⟩ k ha' hp hu (hh k))
  intro k s
  obtain ⟨hr',hgn,hmn,_⟩ := hco k
  exact hg₃ _ ⟨(hx k).1,(hx k).2.le.trans hG₃⟩ ε he hpow g m k hr' hgn hmn (hcov (k+1) 0).1

end
end ConformalQFT.Lattice.Mesh.Quotient
