import ConformalPhi4.BMS.ContoursInput
import ConformalPhi4.BMS.Quadratic
import ConformalPhi4.BMS.Cubic
import ConformalPhi4.BMS.LinearBudget

/-! 附录 A，(rem)。零余项路径扣除二阶项，路径之差扣除线性项。
两次 Schwarz 估计分别给出三次、四次半径增益。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order
open Flow Flow.FC Tiling Classical Interpolation
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem remainder_uniform {n σ : ℕ} {K₁ A κ κ' : ℝ} (hn : 9 ≤ n) (hs : 4 ≤ σ)
    (h₁ : 0 < K₁) (ha : 0 < A) (hk : 0 < κ) (hk' : κ' ∈ Set.Ioc 0 κ)
    (hb : 10*κ ≤ GaussianSquare.budget K₁ σ) (Kᵥ : ℝ) :
    ∃ c₀ > 0, ∀ cmin K G : ℝ, 0 < cmin → 0 < K → 0 < G →
    ∃ B > 0, ∃ L₀ : ℕ, 180 ≤ L₀ ∧ ∀ (L : ℕ) (ho : Odd L), L₀ ≤ L →
    ∃ C > 0, ∃ d₀ > 0,
    ∀ {K₀ Cₗ c ε d η : ℝ} {hσ : 2 ≤ σ}, B ≤ K₀ → C ≤ Cₗ →
    c ∈ Set.Icc cmin c₀ → ε ∈ Set.Ioc (0:ℝ) (1/5) → (L:ℝ)^ε ≤ 4/3 →
    d ∈ Set.Ioc (0:ℝ) d₀ → η ∈ Set.Icc (0:ℝ) (3/16) →
    ∀ {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D},
    LocalEstimates n K₁ K Kᵥ Cₗ A κ κ' c (1/8) G σ L hσ ε d 0 D M →
    ∀ (δ : ℝ) (u : StepInput σ hσ) (v : WeightedKernels), 0 ≤ δ → δ ≤ 1/6 →
    InStepRange n L A A κ c ε d δ η u → CovarianceKernels L ε D.cov v →
    let h := activityRadius c d
    let t := referenceRadius L ε
    let s := globalFieldNorm n L 0 0 h κ u.R
    let s₀ := globalZeroNorm n L 0 0 t u.R
    let R := (concreteStep L ho (scalingDimension ε) D.cov M.P id v u).R
    globalFieldNorm n L 1 0 h κ R ≤ ENNReal.ofReal (K₀*(L:ℝ)^(-(1-ε)/2))*s +
      ENNReal.ofReal (Cₗ*d^(3/4:ℝ)) ∧
    globalZeroNorm n L 1 0 t R ≤ ENNReal.ofReal (K₀*(L:ℝ)^(-(1-ε)/2))*
      (s₀ + ENNReal.ofReal (Cₗ*d^(9/4:ℝ))*s) + ENNReal.ofReal (Cₗ*d^(11/4:ℝ)) := by
  obtain ⟨cq,hcq,Q⟩ := actual_change_uniform hn hs h₁ ha hk Kᵥ
  obtain ⟨cf,hcf,F⟩ := contours_uniform hn hs h₁ ha hk hk' hb
  obtain ⟨cj,hcj,J⟩ := path_jets_uniform hn hs h₁ ha hk hk' hb
  refine ⟨min (min cq 1) (min cf cj),by positivity,?_⟩
  intro cmin K G hmin hK hG
  obtain ⟨B,hB,l,hl,Ln⟩ := linear_uniform hn hs h₁ hK ha hk hk' hb hmin hG
  obtain ⟨lf,_,hF⟩ := F cmin hmin
  obtain ⟨lj,_,hJ⟩ := J cmin hmin
  refine ⟨B,hB,max l (max lf lj),hl.trans (le_max_left _ _),?_⟩
  intro L ho hL
  obtain ⟨T,hT,dl,hdl,hlin⟩ := Ln L ho (by omega)
  obtain ⟨r,hr,P,hP,df,hdf,hf⟩ := hF L ho (by omega)
  obtain ⟨dj,hdj,hj⟩ := hJ L ho (by omega)
  obtain ⟨C,hC,dq,hdq,hq⟩ := Q cmin K hmin hK L ho (by omega)
  obtain ⟨dr,hdr,hlarge⟩ := radius_threshold hr
  refine ⟨max C (max T (jointPrice r P C B T A)),hC.trans_le (le_max_left _ _),
    min (min (min dl df) (min dj dq)) (min dr 1), by positivity,?_⟩
  intro K₀ Cₗ c ε d η hσ hK₀ hCₗ hc he hLe hd hη D M H δ u v hδ hδ' hu hv
  have hcp := hmin.trans_le hc.1
  have hd' : d ∈ Set.Ioc (0:ℝ) 1 := ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have he' : ε ∈ Set.Ioc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have hL' : 180 ≤ L := by omega
  have hLe' : (L:ℝ)^ε ≤ 2 := by linarith
  have hd₀ := hd.1
  have hc₁ := hc.1
  have hcu := hc.2
  have hdu := hd.2
  simp only [le_min_iff] at hcu hdu
  obtain ⟨⟨hcq',hc₁'⟩,hcf',hcj'⟩ := hcu
  obtain ⟨⟨⟨hdl',hdf'⟩,hdj',hdq'⟩,hdr',_⟩ := hdu
  simp only [max_le_iff] at hCₗ
  obtain ⟨hC',hC₁,hC₂⟩ := hCₗ
  have hcpl := (coupling_widen ha hd' hδ' hu.couplings).1
  have hreal : 0 < u.g.re := by
    have hv' := (Complex.abs_re_le_norm _).trans hcpl
    rw [Complex.sub_re,Complex.ofReal_re] at hv'
    linarith [(abs_le.mp hv').1]
  have h₂ := quadratic_vanish M hs ho hL' h₁ he u hreal v hv
  have h₃ := cubic_vanish hn hs ho hL' h₁ ha hk hk' hb hcp he hd' H ⟨hδ,hδ'⟩ u hu
  have hjet := hj ⟨hc₁,hcj'⟩ he hLe' ⟨hd₀,hdj'⟩ ⟨hδ,hδ'⟩ hη D M u hu
  have hcircle := hf ⟨hc₁,hcf'⟩ he hLe' ⟨hd₀,hdf'⟩ ⟨hδ,hδ'⟩ hη D M u hu
  have hchange := hq hC' ⟨hc₁,hcq'⟩ he hLe ⟨hd₀,hdq'⟩ ⟨hδ,hδ'⟩ hη H u v hu hv
  obtain ⟨hreg,hfld,hzero⟩ := hlin ⟨hc₁,hc₁'⟩ he hLe' ⟨hd₀,hdl'⟩ hη H δ u hδ hδ' hu
  exact Interpolation.finish hs ho hB hT ha hcp hr hP hC he' hd' hη.2
    (hlarge _ ⟨hd₀,hdr'⟩) D.cov M.P v hu
    (fun X hx => (hjet X hx).1) (fun X hx => (hjet X hx).2) h₂ h₃
    (fun z => ⟨(hcircle z).1,(hcircle z).2.1,(hcircle z).2.2.1,(hcircle z).2.2.2.1⟩)
    hchange hreg hfld hzero K₀ Cₗ hK₀ hC₁ hC₂

end
end ConformalPhi4.BMS.Order
