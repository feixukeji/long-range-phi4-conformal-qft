import ConformalQFT.MeshFluctuation
import ConformalQFT.MeshSquare

/-! Exponential moments of the block energies. The scalar component
uses the factor L^(-2s); the other components have a uniform Schur
bound. No independence of derivatives is used. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ProbabilityTheory ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff SchwartzMap FourierTransform Real ENNReal
open private GaussianSquare.exp_sum from ConformalPhi4.BMS.RegulatorMoment
noncomputable section
set_option maxHeartbeats 1400000

variable {K : 𝓢(ℝ,ℝ)} {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)

include hr hB hF in
theorem component_bound :
    ∃ C > (0:ℝ), ∀ s : ℝ, ∀ he : s ∈ Ioc (3/4:ℝ) (4/5), ∀ L : ℝ, ∀ hl : 1 ≤ L,
      ∀ k : ℕ, ∀ a ∈ mi 10, ∀ (i : ℕ) (X : Finset Blk), (∀ x ∈ X, x.lev = i) →
      ∀ b ≥ (0:ℝ), b*(C+1) ≤ 1/8 →
      let Y := fun ζ => Real.exp (b / rowFactor s L a * ∑ x ∈ X, qI x (pa a) ζ)
      Integrable Y (noise hs hn he hl k) ∧ (∫ ζ, Y ζ ∂noise hs hn he hl k) ≤ 2 ^ X.card := by
  obtain ⟨C,hC,h⟩ := jet_bound hs hr hB hF hn
  refine ⟨C,hC,?_⟩
  intro s he L hl k a ha i X hX b hb hb' Y
  let P := noise hs hn he hl k
  let r := rowFactor s L a
  have hr₁ : 1 ≤ r := rowFactor_ge he hl a
  have hr₀ := zero_lt_one.trans_le hr₁
  have hv : MeasureTheory.volume (blockRegion X) = X.card := by
    rw [blockRegion,measure_biUnion_finset (FSp.cb_disj hX) (fun x _ => cb_meas x)]
    simp [cb_vol]
  have hvr : MeasureTheory.volume.real (blockRegion X) = X.card := by simp [measureReal_def,hv]
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (blockRegion X)) :=
    ⟨by rw [Measure.restrict_apply_univ,hv]; finiteness⟩
  have hcomp : IsCompact (⋃ x : X, Flow.FC.cube x.val.pos) := isCompact_iUnion fun x => cube_compact _
  obtain ⟨R,hR⟩ := hcomp.exists_bound_of_continuousOn continuousOn_id
  have hU : ∀ᵐ y ∂(MeasureTheory.volume.restrict (blockRegion X)), ‖y‖ ≤ max 0 R := by
    have hm : MeasurableSet (blockRegion X) := X.measurableSet_biUnion fun x _ => cb_meas _
    filter_upwards [ae_restrict_mem hm] with y hy
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp hy
    exact (hR y (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,cb_sub_cube hy⟩)).trans (le_max_right _ _)
  obtain ⟨hc,hp,hi⟩ := h s he L hl k a ha
  have hd (x) : jetCov K F s L k a x x ≤ C*r := (le_abs_self _).trans
    ((hp x x).trans (le_mul_of_one_le_right hC.le hr₁))
  have hsmall : b/r * (C*r+1) ≤ 1/4 := by
    calc
      _ ≤ b/r * (C*r+r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = b*(C+1) := by field_simp
      _ ≤ _ := by linarith
  have H := square_integral (P := P) (pa_meas a) (fun ι _ x w =>
    (((noise_gaussian hs hn he hl k a).comp_right x).smul w).hasGaussianLaw_fun_sum)
    (noise_mean hs hn he hl k a) hc (noise_cov hs hn he hl k a a) hi hd (le_max_left _ _)
    hU (by positivity) hsmall
  have eq (ζ : Sm) : (∫ y in blockRegion X, (pa a ζ : E3 → ℝ) y ^ 2) =
      ∑ x ∈ X, qI x (pa a) ζ :=
    integral_biUnion_finset X (fun x _ => cb_meas x) (FSp.cb_disj hX) (fun x _ => sq_int _ _)
  simp_rw [eq,hvr] at H
  have hm : Measurable Y := ((Finset.measurable_sum X fun x _ =>
    qI_meas x (pa_meas a)).const_mul _).exp
  have hy (ζ) : 0 ≤ Y ζ := (Real.exp_pos _).le
  have hY : Integrable Y P := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hy)).mpr (H.trans_lt ENNReal.ofReal_lt_top)⟩
  have hlog : 4 * (b*C) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  change (∫⁻ ζ, ENNReal.ofReal (Y ζ) ∂P) ≤ _ at H
  rw [← ofReal_integral_eq_lintegral_ofReal hY (ae_of_all _ hy)] at H
  refine ⟨hY,((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp H).trans ?_⟩
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,Real.exp_le_exp]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg X.card))
  change 4*(b/r*(X.card*(C*r))) = _
  field_simp

def jetEnergy (s L : ℝ) (X : Finset Blk) (a : MultiIndex) (ζ : Sm) :=
  (rowFactor s L a)⁻¹ * ∑ x ∈ X, qI x (pa a) ζ

lemma sum_energy {σ : ℕ} {hσ : 2 ≤ σ} (X : Finset Blk) (s L b : ℝ) (ζ : Sm) :
    fluctReg b (b * (L^(2*s))⁻¹) (restrictSmooth σ hσ X ζ) =
      Real.exp (∑ a ∈ mi σ, b * jetEnergy s L X a ζ) := by
  rw [fluctReg,largeReg_restrictSmooth,massEnergy_restrictSmooth,← Real.exp_sum,← Real.exp_add]
  congr 1
  have hz : (0 : MultiIndex) ∈ mi σ := (zeroIndex σ).property
  simp only [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  have he (a : MultiIndex) : b * jetEnergy s L X a ζ =
      (∑ x ∈ X, b * (if a ≠ 0 then qI x (pa a) ζ else 0)) +
        if a = 0 then ∑ x ∈ X, b * (L^(2*s))⁻¹ * qI x LinearMap.id ζ else 0 := by
    by_cases ha : a = 0
    · subst a
      simp [jetEnergy,rowFactor,Finset.mul_sum,qI,pa_zero,mul_assoc]
    simp [ha,jetEnergy,rowFactor,Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hz]

include hr hB hF in
theorem energy_bound {σ : ℕ} (hσ : 2 ≤ σ) (hu : σ ≤ 10) :
    ∃ κ₀ > (0:ℝ), ∀ s : ℝ, ∀ he : s ∈ Ioc (3/4:ℝ) (4/5), ∀ L : ℝ, ∀ hl : 1 ≤ L,
      ∀ k i : ℕ, ∀ X : Finset Blk, (∀ x ∈ X, x.lev = i) → ∀ κ ∈ Ioc 0 κ₀,
      let Y := fun ζ => fluctReg (3*κ) (3*κ * (L^(2*s))⁻¹) (restrictSmooth σ hσ X ζ)
      Integrable Y (noise hs hn he hl k) ∧ (∫ ζ, Y ζ ∂noise hs hn he hl k) ≤ 2 ^ X.card := by
  obtain ⟨C,hC,h⟩ := component_bound hs hr hB hF hn
  refine ⟨GaussianSquare.budget C σ,GaussianSquare.budget_pos hC σ,?_⟩
  intro s he L hl k i X hX κ hk Y
  let N := ((mi σ).card : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr (GaussianSquare.mi_nonempty σ))
  have hsmall : N*(3*κ)*(C+1) ≤ 1/8 := by
    have ht : κ ≤ (24*N*(C+1))⁻¹ := hk.2
    rw [← one_div,le_div_iff₀ (by positivity)] at ht
    linarith
  let Z (a : MultiIndex) (ζ : Sm) := Real.exp (N * (3*κ * jetEnergy s L X a ζ))
  have hZ (a) (ha : a ∈ mi σ) :
      Integrable (Z a) (noise hs hn he hl k) ∧ (∫ ζ, Z a ζ ∂noise hs hn he hl k) ≤ 2^X.card := by
    have hk' := hk.1
    simpa only [Z,jetEnergy,div_eq_mul_inv,← mul_assoc] using
      h s he L hl k a (mem_mi.mpr ((mem_mi.mp ha).trans hu)) i X hX _ (by positivity) hsmall
  have hm : Measurable Y := by
    unfold Y
    simp_rw [sum_energy]
    exact (Finset.measurable_sum _ fun a _ => ((Finset.measurable_sum X fun x _ =>
      qI_meas x (pa_meas a)).const_mul _).const_mul _).exp
  have hi := integrable_finsetSum (mi σ) (fun a ha => (hZ a ha).1)
  have hle (ζ) : Y ζ ≤ (∑ a ∈ mi σ, Z a ζ)/N := by
    unfold Y
    rw [sum_energy]
    exact GaussianSquare.exp_sum _ (GaussianSquare.mi_nonempty σ) (fun a => 3*κ * jetEnergy s L X a ζ)
  have hI : Integrable Y (noise hs hn he hl k) := (hi.div_const N).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (show 0 ≤ Y ζ by unfold Y; rw [sum_energy]; positivity)]
      exact hle ζ)
  refine ⟨hI,(integral_mono hI (hi.div_const N) hle).trans ?_⟩
  rw [integral_div,integral_finsetSum _ fun a ha => (hZ a ha).1,div_le_iff₀ hN]
  refine (Finset.sum_le_sum fun a ha => (hZ a ha).2).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end
end ConformalQFT.Lattice.Mesh
