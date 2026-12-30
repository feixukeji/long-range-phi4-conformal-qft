import ConformalQFT.MeshAdvance
import ConformalQFT.MeshLineReadout
import ConformalQFT.MeshLineDomain
import ConformalQFT.MeshLinePath
import ConformalQFT.MeshRemainder

/-! The actual mesh transformation in normalized coordinates. Analyticity
on input lines is obtained first at each fixed field and then for all the
directional derivatives, with a common bound on the entire open set. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.StepReg Contour
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] BMS.Order.Readout.count BMS.Order.Stability.rcount Dg QEstimate.count

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

def OnLine (n L : ℕ) (U : Set ℂ) (out : ℂ → Input σ hσ) :=
  AnalyticOnNhd ℂ (fun z => (out z).g) U ∧ AnalyticOnNhd ℂ (fun z => (out z).m) U ∧
  ∀ X, IsPoly L 0 X → ∀ (φ : BMS.Field σ hσ X) (j : ℕ), j ≤ n →
    ∀ f : Fin j → BMS.Field σ hσ X,
      AnalyticOnNhd ℂ (fun z => iteratedFDeriv ℝ j ((out z).R X) φ f) U

include hK hr hB hF in
theorem step_uniform (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (hn' : 9 ≤ n)
    (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ c₀ > (0:ℝ), ∀ cmin > (0:ℝ),
    ∃ D > (0:ℝ), ∃ L₀ ≥ 180, ∀ L : ℕ, ∀ ho : Odd L, L₀ ≤ L →
    ∃ C > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, c ∈ Icc cmin c₀ →
    ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 → d ∈ Ioc 0 d₀ → η ≤ 3/16 →
    ∀ k : ℕ,
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let step := advance (σ := σ) (hσ := hσ) F (power ε) ho k μ
    let h := activityRadius c d
    let t := referenceRadius L ε
    let b := ENNReal.ofReal (D*(L:ℝ)^(-(1-ε)/2))
    (∀ u : Input σ hσ, InBox n L k A κ ε c d η u → RemainderSymmetry L 0 u.R →
      let s := BMS.Order.globalFieldNorm n L 0 0 h κ u.R
      let s₀ := BMS.Order.globalZeroNorm n L 0 0 t u.R
      let v := step u
      (∀ X, IsPoly L 0 X → Reg n (v.R X)) ∧
      BMS.Order.globalFieldNorm n L 0 0 h κ v.R ≤ b*s + ENNReal.ofReal (C*d^(3/4:ℝ)) ∧
      BMS.Order.globalZeroNorm n L 0 0 t v.R ≤ b*(s₀ + ENNReal.ofReal (C*d^(9/4:ℝ))*s) +
        ENNReal.ofReal (C*d^(11/4:ℝ)) ∧
      (u.w = orbitKernel F (power ε) L k →
        RemainderSymmetry L 0 v.R ∧ v.w = orbitKernel F (power ε) L (k+1))) ∧
    ∀ (u v : Input σ hσ) {U : Set ℂ}, IsOpen U →
      (∀ z ∈ U, InBox n L k A κ ε c d η (u.line v z)) →
      (∀ z ∈ U, RemainderSymmetry L 0 (u.line v z).R) →
      OnLine n L U (fun z => step (u.line v z)) := by
  obtain ⟨ρ,hρ,R⟩ := remainder_uniform (hσ := hσ) hs hr hB hF hn hc hn' hσ' hu hA
  obtain ⟨τ,hτ,T⟩ := line_domain (hσ := hσ) hs hr hB hF hn hn' hσ' hu hA
  obtain ⟨ν,hν,N⟩ := line_readout (hσ := hσ) hs hr hB hF hn hn' hσ' hu
  obtain ⟨π₀,hπ,S⟩ := advance_symmetry (hσ := hσ) hs hK hr hB hF hn hn' hσ' hu
  refine ⟨min (min ρ τ) (min ν π₀),by positivity,?_⟩
  intro κ hk
  have hκ := hk.2
  simp only [le_min_iff] at hκ
  obtain ⟨c₁,hc₁,R'⟩ := R κ ⟨hk.1,hκ.1.1⟩ κ ⟨hk.1,le_rfl⟩
  obtain ⟨c₂,hc₂,T'⟩ := T κ ⟨hk.1,hκ.1.2⟩
  refine ⟨min c₁ c₂,by positivity,?_⟩
  intro cmin hmin
  obtain ⟨D,hD,L₀,hL₀,HR⟩ := R' cmin hmin
  refine ⟨D,hD,L₀,hL₀,?_⟩
  intro L ho hL
  obtain ⟨C,hC,d₁,hd₁,H⟩ := HR L ho hL
  obtain ⟨d₂,hd₂,HT⟩ := T' cmin hmin L ho
  refine ⟨C,hC,min d₁ d₂,by positivity,?_⟩
  intro ε d c η hcc he hLe hd hη k μ step h t b
  have hcp := hmin.trans_le hcc.1
  obtain ⟨hcR,hcT⟩ := le_min_iff.mp hcc.2
  obtain ⟨hdR,hdT⟩ := le_min_iff.mp hd.2
  have hb (u : Input σ hσ) (hu : InBox n L k A κ ε c d η u) (hv : RemainderSymmetry L 0 u.R) :
      (∀ X, IsPoly L 0 X → Reg n ((step u).R X)) ∧
      BMS.Order.globalFieldNorm n L 0 0 h κ (step u).R ≤
        b*BMS.Order.globalFieldNorm n L 0 0 h κ u.R + ENNReal.ofReal (C*d^(3/4:ℝ)) ∧
      BMS.Order.globalZeroNorm n L 0 0 t (step u).R ≤
        b*(BMS.Order.globalZeroNorm n L 0 0 t u.R +
          ENNReal.ofReal (C*d^(9/4:ℝ))*BMS.Order.globalFieldNorm n L 0 0 h κ u.R) +
        ENNReal.ofReal (C*d^(11/4:ℝ)) := by
    obtain ⟨hreg,hf,hz⟩ := H ⟨hcc.1,hcR⟩ he hLe ⟨hd.1,hdR⟩ hη k u hu hv
    obtain ⟨hreg',hf',hz'⟩ := advance_norms F (power ε) ho k μ u h t κ hreg
    exact ⟨hreg',hf'.trans_le hf,hz'.trans_le hz⟩
  constructor
  · intro u hbox hsym s s₀ v
    obtain ⟨hreg,hf,hz⟩ := hb u hbox hsym
    exact ⟨hreg,hf,hz,S κ ⟨hk.1,hκ.2.2⟩ ho he hd.1 hcp k u hbox hsym⟩
  intro u v U hU hbox hsym
  obtain ⟨hcoef,hg,hm⟩ := N κ ⟨hk.1,hκ.2.1⟩ ho he hd.1 hcp k u v hU hbox
  obtain ⟨hi,hctrl⟩ := HT ⟨hcc.1,hcT⟩ he (hLe.trans (by norm_num)) ⟨hd.1,hdT⟩ k u v hbox
  let M := b * ENNReal.ofReal (A*d^(3/4-η)) + ENNReal.ofReal (C*d^(3/4:ℝ))
  have hM : M ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
  have hh : 0 < h := mul_pos hcp (Real.rpow_pos_of_pos hd.1 _)
  have hmain (z) (hz : z ∈ U) := hb (u.line v z) (hbox z hz) (hsym z hz)
  refine ⟨hg,hm,fun X hx => BMS.Order.analytic_jet (trace_bound_uniform hσ') hU
    (F := fun z => (step (u.line v z)).R X) (κ := κ) hh hM
    (fun z hz => (le_polymerNorm ho.pos le_rfl hx _).trans ((hmain z hz).2.1.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hbox z hz).2.2.2.2.1 zero_le) le_rfl)))
    (fun z hz => ((hmain z hz).1 _ hx).smooth) ?_⟩
  intro φ z hz
  let Z := X.image (blockAtLayer 1)
  let ψ := layerFieldEquiv hx.2 1 φ
  have hZ : IsPoly L 1 Z := isPoly_blockAtLayer ho.pos hx
  obtain ⟨hk',hp'⟩ := hctrl Z hZ ψ
  have hpath := path_diff F ε ho k μ u v hU hz hZ ψ
    (fun Y hy j => (hcoef _ Y hy j).differentiableAt (hU.mem_nhds hz)) hi hk' hp'
  have hterm := terminal_diff F (power ε) ho k μ u v ψ
    (hg z hz).differentiableAt (hm z hz).differentiableAt
  simp only [step,advance,relabelRemainder,dif_pos hx]
  exact (hpath.sub hterm).differentiableWithinAt

end
end ConformalQFT.Lattice.Mesh
