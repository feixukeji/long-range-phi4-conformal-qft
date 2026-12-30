import ConformalQFT.MeshLinearGlobal
import ConformalQFT.MeshLinearTerm
import ConformalQFT.MeshRadii
import ConformalPhi4.BMS.LinearBudget

/-! Uniform linear estimate for the mesh transformation. In particular
the prefactor of the contraction is chosen before the blocking factor. -/
namespace ConformalQFT.Lattice.Mesh.Contour
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.Interpolation BMS.Order.Stability
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {n σ : ℕ} {hσ : 2 ≤ σ} {A : ℝ}

include hr hB hF in
theorem linear_uniform (hn' : 9 ≤ n) (hσ' : 4 ≤ σ) (hu : σ ≤ 10) (A : ℝ) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ,
    ∃ c₀ > (0:ℝ), ∀ cmin > (0:ℝ), ∃ D > (0:ℝ), ∀ L : ℕ, ∀ ho : Odd L, 4096^9 ≤ L →
    ∃ T > (0:ℝ), ∃ d₀ > (0:ℝ), ∀ {ε d c η : ℝ}, c ∈ Icc cmin c₀ →
    ∀ he : ε ∈ Ioc (0:ℝ) (1/5), (L:ℝ)^ε ≤ 2 → d ∈ Ioc 0 d₀ →
    ∀ (k : ℕ) (u : Input σ hσ), InBox n L k A κ ε c d η u → RemainderSymmetry L 0 u.R →
    let μ := noise hs hn (power_interval he) (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k
    let R := meshLinear (L^k) ho ε (ct F ε L k) μ u
    let h := activityRadius c d
    let t := referenceRadius L ε
    let b := ENNReal.ofReal (D*(L:ℝ)^(-(1-ε)/2))
    let s := BMS.Order.globalFieldNorm n L 0 0 h κ u.R
    let s₀ := BMS.Order.globalZeroNorm n L 0 0 t u.R
    BMS.Order.Smooth n L R ∧ BMS.Order.globalFieldNorm n L 1 0 h κ R ≤ b*s ∧
      BMS.Order.globalZeroNorm n L 1 0 t R ≤ b*(s₀ + ENNReal.ofReal (T*d^(9/4:ℝ))*s) := by
  obtain ⟨J,hJ,_,hcov⟩ := cov_control hB hF hn A
  obtain ⟨κ₀,hκ₀,H⟩ := Linear.weighted_term (hσ := hσ) hs hr hB hF hn hn' hσ' hu
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hk κ' hk'
  obtain ⟨U,_,H'⟩ := H κ hk κ' hk'
  refine ⟨cap n J,(cap_bounds n J).1,?_⟩
  intro cmin hmin
  obtain ⟨G,_,ht⟩ := H' cmin hmin
  refine ⟨_,BMS.Order.Linear.constant_pos n J U cmin G,?_⟩
  intro L ho hl
  have hℓ : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  obtain ⟨d₀,hd₀,hth⟩ := choose_threshold (A := A) (J := J) hn' ho.pos hmin
  refine ⟨((L:ℝ)/cmin)^n,by positivity,d₀,hd₀,?_⟩
  intro ε d c η hcc he hLe hd k u hbox hsym μ R h t b s s₀
  obtain ⟨hd₁,hcap,hm,hratio,hh⟩ := hth d hd ε he c hcc.1
  have hsc : Scales n L A J ε c d :=
    ⟨he,hLe,⟨hd.1,hd₁⟩,hmin.trans_le hcc.1,hcc.2,hcap,hm,hratio⟩
  have hb := (hcov ho.pos he (k+1) 0).1
  have hterm := ht ho (by exact_mod_cast hl) hJ hb hcc.1 hh hsc k u hbox hsym
  exact Linear.sum_bound (M := L^k) (J := J) (T := U) (G := G) hn' ho ho.pow hsc.ep
    hsc.2.2.1 hmin hcc.1 (cov F ε L (k+1) 0) μ u hterm

/- The polynomial-coordinate estimates in `rough_bounds` use only the
two input norms. The continuum kernel coordinate may be set to zero. -/
lemma zero_kernel_range {L k : ℕ} {κ ε c d η : ℝ} {u : Input σ hσ}
    (hA : 0 < A) (hbox : InBox n L k A κ ε c d η u) (hsym : RemainderSymmetry L 0 u.R) :
    BMS.Order.InStepRange n L A A κ c ε d (1/6) η (⟨u.g,u.m,0,u.R⟩ : StepInput σ hσ) := by
  refine ⟨hbox.1,?_,hsym,hbox.2.2.1,hbox.2.2.2.1,hbox.2.2.2.2.1,hbox.2.2.2.2.2⟩
  refine ciSup_le fun p => ?_
  change ‖(0 : WeightedKernels).data p‖ ≤ A
  rw [show (0 : WeightedKernels).data p = 0 from rfl,norm_zero]
  exact hA.le

end
end ConformalQFT.Lattice.Mesh.Contour
