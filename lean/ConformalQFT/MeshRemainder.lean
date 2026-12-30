import ConformalQFT.MeshFourDisks
import ConformalQFT.MeshFinalQ
import ConformalQFT.MeshLinearBound

/-! The two remainder estimates for a moving comparison coupling. The
coefficient of the linear part is independent of the blocking factor,
and the zero-field estimate retains the mixed term. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.StepReg
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
set_option Elab.async false
attribute [local irreducible] BMS.Order.Readout.count BMS.Order.Stability.rcount Dg QEstimate.count

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

include hr hB hF in
theorem remainder_uniform (hc : ∀ z : ℤ, K z = if z = 0 then 1 else 0) (hn' : 9 ≤ n)
    (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (hA : 0 < A) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ,
    ∃ c₀ > (0:ℝ), ∀ cmin > (0:ℝ), ∃ D > (0:ℝ), ∃ L₀ ≥ 180,
    ∀ L : ℕ, ∀ ho : Odd L, L₀ ≤ L →
    ∃ C > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, c ∈ Icc cmin c₀ →
    ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 4/3 → d ∈ Ioc 0 d₀ → η ≤ 3/16 →
    ∀ (k : ℕ) (u : Input σ hσ), InBox n L k A κ ε c d η u → RemainderSymmetry L 0 u.R →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let R := (meshStep F (power ε) ho k μ u).R
    let h := activityRadius c d
    let t := referenceRadius L ε
    let b := ENNReal.ofReal (D*(L:ℝ)^(-(1-ε)/2))
    let s := BMS.Order.globalFieldNorm n L 0 0 h κ u.R
    let s₀ := BMS.Order.globalZeroNorm n L 0 0 t u.R
    (∀ X, Reg n (R X)) ∧
    BMS.Order.globalFieldNorm n L 1 0 h κ R ≤ b*s + ENNReal.ofReal (C*d^(3/4:ℝ)) ∧
    BMS.Order.globalZeroNorm n L 1 0 t R ≤ b*(s₀ + ENNReal.ofReal (C*d^(9/4:ℝ))*s) +
      ENNReal.ofReal (C*d^(11/4:ℝ)) := by
  obtain ⟨κq,hκq,Hq⟩ := terminal_change (hσ := hσ) hs hr hB hF hn hn' hσ' hu hA
  obtain ⟨κf,hκf,Hf⟩ := four_disks (hσ := hσ) hs hr hB hF hn hc hn' hσ' hu hA
  obtain ⟨κr,hκr,Hr⟩ := contours (hσ := hσ) hs hr hB hF hn hn' hσ' hu hA
  obtain ⟨κl,hκl,Hl⟩ := linear_uniform (hσ := hσ) hs hr hB hF hn hn' hσ' hu A
  refine ⟨min (min κq κf) (min κr κl),by positivity,?_⟩
  intro κ hk κ' hk'
  have hk₀ := hk.2
  simp only [le_min_iff] at hk₀
  obtain ⟨cq,hcq,hq⟩ := Hq κ ⟨hk.1,hk₀.1.1⟩ κ' hk'
  obtain ⟨cf,hcf,hf⟩ := Hf κ ⟨hk.1,hk₀.1.2⟩ κ' hk'
  obtain ⟨cr,hcr,hrg⟩ := Hr κ ⟨hk.1,hk₀.2.1⟩ κ' hk'
  obtain ⟨cl,hcl,hlin⟩ := Hl κ ⟨hk.1,hk₀.2.2⟩ κ' hk'
  refine ⟨min (min cq cf) (min cr cl),by positivity,?_⟩
  intro cmin hmin
  obtain ⟨D,hD,hl⟩ := hlin cmin hmin
  obtain ⟨lf,hlf,hfd⟩ := hf cmin hmin
  obtain ⟨lr,_,hrd⟩ := hrg cmin hmin
  refine ⟨D,hD,max lf (max lr (4096^9)),hlf.trans (le_max_left ..),?_⟩
  intro L ho hL
  simp only [max_le_iff] at hL
  obtain ⟨T,hT,dl,hdl,HL⟩ := hl L ho hL.2.2
  obtain ⟨r,hr',df,hdf,HF⟩ := hfd L ho hL.1
  obtain ⟨_,_,dr,hdr,HR⟩ := hrd L ho hL.2.1
  obtain ⟨C,hC,dq,hdq,HQ⟩ := hq cmin hmin L ho (by omega)
  let C₀ := max T (jointPrice r 1 C D T A)
  refine ⟨C₀,hT.trans_le (le_max_left ..),min (min dl df) (min dr (min dq 1)),by positivity,?_⟩
  intro ε d c η hcc he hLe hd hη k u hbox hsym μ R h t b s s₀
  have hh := hcc.2
  have hδ := hd.2
  simp only [le_min_iff] at hh hδ
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hd.1,hδ.2.2.2⟩
  have hLe' := hLe.trans (by norm_num : (4:ℝ)/3 ≤ 2)
  have he' : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  obtain ⟨hJ,hJ₁,hJ₂⟩ := HL ⟨hcc.1,hh.2.2⟩ he hLe' ⟨hd.1,hδ.1.1⟩ k u hbox hsym
  obtain ⟨hlarge,hG,hH,h₂,h₃,hdisk⟩ :=
    HF ⟨hcc.1,hh.1.2⟩ he hLe' ⟨hd.1,hδ.1.2⟩ hη k u hbox
  obtain ⟨⟨hQ,hT',hq₁,hq₂,ht₁,ht₂⟩,hreg⟩ :=
    HQ ⟨hcc.1,hh.1.1⟩ he hLe ⟨hd.1,hδ.2.2.1⟩ hη k u hbox
  have hp := (HR ⟨hcc.1,hh.2.1⟩ he hLe' ⟨hd.1,hδ.2.1⟩ k u hbox).2.2.2.1
  have hR : R = Step.path F (power ε) ho k μ u 1 - terminal F (power ε) ho k μ u := rfl
  rw [hR]
  refine ⟨fun X => (hp 1 X).sub (hreg X),?_⟩
  have hu' := zero_kernel_range hA hbox hsym
  obtain ⟨ha,hz⟩ := rough_bounds hD hT hA ho.pos he'.2 hd' hη hu' hJ₁ hJ₂
  let W := max C (rough D T A)
  have hw : C ≤ W := le_max_left ..
  have hw' : rough D T A ≤ W := le_max_right ..
  have hpos := hd.1
  have hhp : 0 < h := mul_pos (hmin.trans_le hcc.1) (Real.rpow_pos_of_pos hpos _)
  have htp := (BMS.Order.reference_bounds ho.pos he').1
  obtain ⟨hf',hz'⟩ := combine_defects hσ' ho.pos hhp htp hr' hd' hlarge zero_le_one hC.le
    (hC.trans_le hw) hG hH hQ hJ hT' h₂ h₃ hdisk hq₁ hq₂
    (ha.trans (relax hw' (by positivity))) (hz.trans (relax hw' (by positivity)))
    (ht₁.trans (relax hw (by positivity))) (ht₂.trans (relax hw (by positivity)))
  have hct : T ≤ C₀ := le_max_left ..
  have hprice : totalCost r 1 C W ≤ C₀ := le_max_right ..
  exact ⟨hf'.trans (add_le_add hJ₁ (relax hprice (by positivity))),
    hz'.trans (add_le_add (hJ₂.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (relax hct (by positivity)) zero_le)) zero_le))
        (relax hprice (by positivity)))⟩

end
end ConformalQFT.Lattice.Mesh.Contour
