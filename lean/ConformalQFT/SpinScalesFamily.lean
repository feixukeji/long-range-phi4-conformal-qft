import ConformalQFT.SpinTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The test family of §4.7. Sampling at `Λ*r` equals sampling the dilated
test at `Λ`. Its continuum Laplace transform is independent of `r`. -/

namespace ConformalQFT.Lattice.SpinScales

open MeasureTheory ConformalPhi4 Filter Topology Set
open scoped ContDiff

noncomputable section

def dilate (Δ : ℝ) {r : ℝ} (hr : 0 < r) (f : Test) : Test :=
  r^(Δ-3) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))) f)

lemma dilate_apply (Δ : ℝ) {r : ℝ} (hr : 0 < r) (f : Test) (x : R3) :
    dilate Δ hr f x = r^(Δ-3) * f (r⁻¹ • x) := rfl

lemma sampled_dilate (Δ : ℝ) {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (f : Test) (σ : Spin) :
    sampled Δ Λ (dilate Δ hr f) σ = sampled Δ (Λ*r) f σ := by
  refine tsum_congr fun z => ?_
  rw [dilate_apply, smul_smul, Real.mul_rpow hΛ.le hr.le, mul_inv_rev]
  ring

lemma common_support (Δ L : ℝ) {f : Test} (hf : HasCompactSupport f) :
    ∃ K : Set R3, IsCompact K ∧ ∀ r ∈ Icc (1:ℝ) L, ∀ hr : 0 < r,
      tsupport (dilate Δ hr f) ⊆ K := by
  let K := (fun z : ℝ × R3 => z.1 • z.2) '' (Icc 1 L ×ˢ tsupport f)
  have hk : IsCompact K :=
    (isCompact_Icc.prod hf.isCompact).image (continuous_fst.smul continuous_snd)
  refine ⟨K, hk, fun r h hr => closure_minimal ?_ hk.isClosed⟩
  intro x hx
  have hx' : f (r⁻¹ • x) ≠ 0 := by
    intro he
    exact hx (by rw [dilate_apply, he, mul_zero])
  exact ⟨(r, r⁻¹ • x), ⟨h, subset_tsupport f hx'⟩, smul_inv_smul₀ hr.ne' x⟩

lemma family_smooth (Δ : ℝ) (f : Test) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 => z.1^(Δ-3) * f (z.1⁻¹ • z.2)) (Ioi 0 ×ˢ univ) := by
  have hp (z : ℝ × R3) (hz : z ∈ Ioi (0:ℝ) ×ˢ (univ : Set R3)) : 0 < z.1 := hz.1
  refine ContDiffOn.mul (contDiffOn_fst.rpow_const_of_ne fun z hz => ?_)
    (f.smooth'.comp_contDiffOn ((contDiffOn_fst.inv fun z hz => (hp z hz).ne').smul
      contDiffOn_snd))
  exact (hp z hz).ne'

def family (Δ L : ℝ) (f : Test) (r : Icc (1:ℝ) L) : Test :=
  dilate Δ (zero_lt_one.trans_le r.property.1) f

private lemma family_deriv (Δ L : ℝ) (f : Test) (n : ℕ) :
    Continuous (fun z : (Icc (1:ℝ) L) × R3 => iteratedFDeriv ℝ n (family Δ L f z.1) z.2) := by
  have he (r : Icc (1:ℝ) L) (x : R3) :
      iteratedFDeriv ℝ n (family Δ L f r) x =
        (r.val^(Δ-3)) • ((r.val⁻¹)^n • iteratedFDeriv ℝ n f (r.val⁻¹ • x)) := by
    have hf : ContDiff ℝ n (fun x : R3 => f (r.val⁻¹ • x)) :=
      (f.smooth n).comp (contDiff_id.const_smul _)
    change iteratedFDeriv ℝ n (r.val^(Δ-3) • (fun x : R3 => f (r.val⁻¹ • x))) x = _
    rw [iteratedFDeriv_const_smul_apply hf.contDiffAt, iteratedFDeriv_comp_const_smul _ (f.smooth n)]
  simp_rw [he]
  have hr : Continuous (fun z : (Icc (1:ℝ) L) × R3 => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hn (z : (Icc (1:ℝ) L) × R3) : z.1.val ≠ 0 := (zero_lt_one.trans_le z.1.property.1).ne'
  have hi := hr.inv₀ hn
  exact (hr.rpow_const (fun z => Or.inl (hn z))).smul ((hi.pow n).smul
    (((f.smooth n).continuous_iteratedFDeriv le_rfl).comp (hi.smul continuous_snd)))

/-- Compactness in the Schwartz topology, with all weighted derivatives
controlled on the same compact set. -/
lemma family_compact (Δ L : ℝ) {f : Test} (hf : HasCompactSupport f) :
    IsCompact (range (family Δ L f)) := by
  obtain ⟨K, hk, hs⟩ := common_support Δ L hf
  let F := family Δ L f
  have hs' (r : Icc (1:ℝ) L) : tsupport (F r) ⊆ K := hs _ r.property _
  apply isCompact_range
  refine continuous_iff_continuousAt.mpr fun r => ?_
  rw [ContinuousAt, (schwartz_withSeminorms ℝ R3 ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let D (r : Icc (1:ℝ) L) (x : R3) := iteratedFDeriv ℝ n (F r) x
  have hD : Continuous (fun z : Icc (1:ℝ) L × R3 =>
      ‖z.2‖^k * ‖D z.1 z.2 - D r z.2‖) :=
    (continuous_snd.norm.pow k).mul (((family_deriv Δ L f n).sub
      (((F r).smooth n).continuous_iteratedFDeriv le_rfl |>.comp continuous_snd)).norm)
  have ht : ∀ᶠ t in 𝓝 r, ∀ x ∈ K, ‖x‖^k * ‖D t x - D r x‖ < ε/2 := by
    refine hk.eventually_forall_of_forall_eventually fun x _ => ?_
    exact (hD.tendsto (r,x)).eventually (gt_mem_nhds (by simp [hε]))
  filter_upwards [ht] with t ht'
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (F t - F r)
    (half_pos hε).le fun x => ?_) (half_lt_self hε)
  change ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(F t) - ⇑(F r)) x‖ ≤ ε / 2
  rw [iteratedFDeriv_sub_apply ((F t).smooth n).contDiffAt ((F r).smooth n).contDiffAt]
  by_cases hx : x ∈ K
  · exact (ht' x hx).le
  · have hz (q : Icc (1:ℝ) L) : iteratedFDeriv ℝ n (F q) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hs' q (tsupport_iteratedFDeriv_subset n h))
    rw [hz, hz, sub_zero, norm_zero, mul_zero]
    exact (half_pos hε).le

lemma laplace_dilate {ν : Law} {Δ r : ℝ} (hi : IsScaleInvariantField Δ ν) (hr : 0 < r)
    (f : Test) :
    (∫ φ, Real.exp (φ (dilate Δ hr f)) ∂ν) = ∫ φ, Real.exp (φ f) ∂ν := by
  have hs := hi.scale r hr 1 (fun _ => f) (fun _ => dilate Δ hr f) (fun _ x => by
    simp [dilate_apply, R3])
  let H (y : Fin 1 → ℝ) := Real.exp (y 0)
  have hH : Measurable H := (measurable_pi_apply 0).exp
  have hm (g : Test) : Measurable (fun φ : Config => fun _ : Fin 1 => φ g) :=
    measurable_pi_lambda _ fun _ => (FieldBorel.cont_ev g).measurable
  have he := congrArg (fun μ => ∫ y, H y ∂μ) hs
  rw [integral_map (hm _).aemeasurable hH.aestronglyMeasurable,
    integral_map (hm _).aemeasurable hH.aestronglyMeasurable] at he
  exact he

/-- This is the normalization change between the uniform mesh-scale Laplace
estimate on the family `f_r` and the estimate on the interval of real scales. -/
lemma mesh_interval {π : State} {ν : Law} {Δ Λ r : ℝ} (hi : IsScaleInvariantField Δ ν)
    (hΛ : 0 < Λ) (hr : 0 < r) (f : Test) (δ : ℝ) :
    (Integrable (fun σ => Real.exp (sampled Δ Λ (dilate Δ hr f) σ)) π ∧
      |(∫ σ, Real.exp (sampled Δ Λ (dilate Δ hr f) σ) ∂π) -
        ∫ φ, Real.exp (φ (dilate Δ hr f)) ∂ν| < δ) ↔
    (Integrable (fun σ => Real.exp (sampled Δ (Λ*r) f σ)) π ∧
      |(∫ σ, Real.exp (sampled Δ (Λ*r) f σ) ∂π) - ∫ φ, Real.exp (φ f) ∂ν| < δ) := by
  simp only [sampled_dilate Δ hΛ hr, laplace_dilate hi hr]

end
end ConformalQFT.Lattice.SpinScales
