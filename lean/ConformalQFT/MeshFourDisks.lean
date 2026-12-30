import ConformalQFT.MeshContours
import ConformalQFT.MeshCubic
import ConformalPhi4.BMS.LinearBudget

/-! Four disks for the mesh paths with and without the remainder. The
same choice of constants controls both paths and their leading terms. -/

namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.Interpolation
open scoped ENNReal SchwartzMap Real FourierTransform

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

include hr hB hF in
theorem four_disks (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (hn' : 9 ≤ n)
    (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ,
    ∃ c₀ > (0:ℝ), ∀ cmin > (0:ℝ), ∃ L₀ ≥ 180, ∀ L : ℕ, ∀ ho : Odd L, L₀ ≤ L →
    ∃ r > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, c ∈ Icc cmin c₀ →
      ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 2 → d ∈ Ioc 0 d₀ → η ≤ 3/16 →
    ∀ (k : ℕ) (u : Input σ hσ), InBox n L k A κ ε c d η u →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let G := Mesh.Step.path F (power ε) ho k μ u
    let H := Mesh.Step.path F (power ε) ho k μ u.withoutR
    let Q := Mesh.Step.second F (power ε) L k u
    let J := meshLinear (L^k) ho ε (ct F ε L k) μ u
    let h := activityRadius c d
    let t := referenceRadius L ε
    1 < BMS.Order.Interpolation.radius r d (3/16) ∧
    (∀ X, IsPoly L 1 X → EntireJet n (fun z => G z X)) ∧ (∀ X, IsPoly L 1 X → EntireJet n (fun z => H z X)) ∧
    (∀ X, IsPoly L 1 X → ∀ φ, BMS.Order.Vanish 2 (fun z => H z X φ - z^2 * Q X φ)) ∧
    (∀ X, IsPoly L 1 X → ∀ φ, BMS.Order.Vanish 3 (fun z => G z X φ - H z X φ - z^3 * J X φ)) ∧
    ∀ z : ℂ,
      (‖z‖ ≤ BMS.Order.Interpolation.radius r d (1/4) → BMS.Order.globalFieldNorm n L 1 0 h κ (H z) ≤ ENNReal.ofReal 1) ∧
      (‖z‖ ≤ BMS.Order.Interpolation.radius r d (11/12) → BMS.Order.globalZeroNorm n L 1 0 t (H z) ≤ ENNReal.ofReal 1) ∧
      (‖z‖ ≤ BMS.Order.Interpolation.radius r d (3/16) → BMS.Order.globalFieldNorm n L 1 0 h κ (G z) ≤ ENNReal.ofReal 1) ∧
      (‖z‖ ≤ BMS.Order.Interpolation.radius r d (11/16) → BMS.Order.globalZeroNorm n L 1 0 t (G z) ≤ ENNReal.ofReal 1) := by
  obtain ⟨κ₀,hκ₀,hreg⟩ := contours (hσ := hσ) hs hr hB hF hn hn' hσ' hu hA
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk κ' hk'
  obtain ⟨c₀,hc₀,hfield⟩ := hreg κ hk κ' hk'
  refine ⟨c₀,hc₀,?_⟩
  intro cmin hmin
  obtain ⟨L₀,hL₀,hscale⟩ := hfield cmin hmin
  refine ⟨L₀,hL₀,?_⟩
  intro L ho hL
  obtain ⟨r,hr',δ,hδ,hpath⟩ := hscale L ho hL
  obtain ⟨δr,hδr,hlarge⟩ := radius_threshold hr'
  refine ⟨r,hr',min δ (min δr 1),by positivity,?_⟩
  intro ε d c η hcc he hLe hd hη k u hbox μ G H Q J h t
  obtain ⟨hdδ,hdmin⟩ := le_min_iff.mp hd.2
  obtain ⟨hdr,hd₁⟩ := le_min_iff.mp hdmin
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hd.1,hd₁⟩
  have hh : 0 < h := mul_pos (hmin.trans_le hcc.1) (Real.rpow_pos_of_pos hd.1 _)
  have hg : 0 < u.g.re := by
    have hv := (Complex.abs_re_le_norm _).trans hbox.1.1
    rw [Complex.sub_re, Complex.ofReal_re] at hv
    linarith only [hd.1, (abs_le.mp hv).1]
  obtain ⟨hi,had,hG,_,hfull⟩ := hpath hcc he hLe ⟨hd.1,hdδ⟩ k u hbox
  obtain ⟨_,had₀,hH,_,hbare⟩ := hpath hcc he hLe ⟨hd.1,hdδ⟩ k u.withoutR hbox.withoutR
  refine ⟨hlarge d ⟨hd.1,hdr⟩,hG,hH,?_,?_,?_⟩
  · intro X hx φ
    exact (Mesh.Step.quadratic_lead hs hn (power_interval he) hc ho k u hg hbox.2.1 hx φ).vanish
  · intro X hx φ
    exact Contour.cubic_vanish (n := n) (α := fluctuationStrength L ε κ') F ε ho k μ u
      hk.1 hh hx φ hbox.2.2.1 hi had had₀
  · intro z
    refine ⟨fun hz => hbare (star := false) (z := z) ?_,
      fun hz => hbare (star := true) (z := z) ?_,
      fun hz => hfull (star := false) (z := z) ?_,
      fun hz => hfull (star := true) (z := z) ?_⟩
    · exact fit_disk hd' hr' (a := 1/4) le_rfl (by norm_num [degree]) hz
    · exact fit_disk hd' hr' (a := 11/12) le_rfl (by norm_num [degree]) hz
    · exact fit_disk hd' hr' (a := 3/16) (by norm_num [tilt])
        (by simp only [degree, Bool.false_eq_true, if_false]; linarith only [hη]) hz
    · exact fit_disk hd' hr' (a := 11/16) (by norm_num [tilt])
        (by simp only [degree, if_true]; linarith only [hη]) hz

end ConformalQFT.Lattice.Mesh.Contour
