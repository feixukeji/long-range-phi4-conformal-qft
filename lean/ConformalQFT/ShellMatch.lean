import ConformalQFT.ShellLong
import ConformalQFT.ShellReference

/-! Matching two normalized decompositions. The short parts are in L¹
in position, the long parts are in L¹ in frequency. Fourier inversion
of their difference identifies the long parts outside the short range,
without a pointwise convention for the full covariance at zero. -/
namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4 Filter Topology Flow.FC
open scoped Real FourierTransform SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

variable {s : ℝ} {u v : 𝓢(R3,ℝ)} {F : 𝓢(ℝ,ℝ)}

lemma profile_spectrum (hs : s ∈ Ioc (3/4:ℝ) (4/5))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (p : R3) (hp : p ≠ 0) :
    (∫ r in Ioi (0:ℝ), waveBand s u r p) = (↑((2*π*‖p‖)^(-(2*s)):ℝ) : ℂ) := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hr : 0 < 2 * π * ‖p‖ := by positivity
  have he := (profile_partition hs' hr F.continuous.measurable hn).2
  rw [← Real.rpow_two,← Real.rpow_mul hr.le,mul_neg] at he
  rw [← he,← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun r h => ?_
  have h₀ : 0 < r := h
  have hf := hu ((2*π) • (r • p))
  rw [inv_smul_smul₀ (by positivity),norm_smul_of_nonneg (by positivity),
    norm_smul_of_nonneg h₀.le,mul_left_comm] at hf
  rw [waveBand,hf,← Complex.ofReal_mul,Real.rpow_sub_one h₀.ne',div_mul_eq_mul_div]

lemma reference_full {D : DCutoff} (hs : s ∈ Ioc (3/4:ℝ) (4/5))
    (hn : UV.Normalized D ((3-2*s)/2)) :
    ∃ v : 𝓢(R3,ℝ), (∀ x, v x = D.u x) ∧ ∀ p : R3, p ≠ 0 →
      (∫ r in Ioi (0:ℝ), waveBand s v r p) = (↑((2*π*‖p‖)^(-(2*s)):ℝ) : ℂ) := by
  obtain ⟨v,hv,_,hi,h⟩ := reference_spectrum hs hn
  refine ⟨v,hv,fun p hp => ?_⟩
  rw [← h p hp,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [waveBand,Complex.ofReal_mul]
  congr 1
  exact Complex.ext rfl (hi _)

lemma short_zero {R : ℝ} (hu : ∀ x, R ≤ ‖x‖ → u x = 0) (s : ℝ)
    {x : R3} (hx : R ≤ ‖x‖) : short s u x = 0 := by
  refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
  have he : R ≤ ‖r⁻¹ • x‖ := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.1.le)]
    exact hx.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ hr.1 |>.mpr hr.2))
  simp only [hu _ he,mul_zero,Pi.zero_apply]

lemma split_spectrum (hs : s ∈ Icc (3/4:ℝ) (4/5)) {p : R3}
    (he : (∫ r in Ioi (0:ℝ), waveBand s u r p) ≠ 0) :
    (∫ r in Ioi (0:ℝ), waveBand s u r p) =
      𝓕 (fun x => (short s u x : ℂ)) p + longSpectrum s u p := by
  have hi : IntegrableOn (fun r => waveBand s u r p) (Ioi 0) :=
    Integrable.of_integral_ne_zero he
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    short_transform hs]
  rfl

private lemma ft_sub {a b : R3 → ℂ} (ha : Integrable a) (hb : Integrable b) (p : R3) :
    𝓕 (a-b) p = 𝓕 a p - 𝓕 b p := by
  simp only [Real.fourier_eq,Pi.sub_apply,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff p).mpr ha)
    ((Real.fourierIntegral_convergent_iff p).mpr hb)

theorem exterior_match (hs : s ∈ Icc (3/4:ℝ) (4/5))
    (hu : ∀ x, 1 ≤ ‖x‖ → u x = 0) (hv : ∀ x, 1 ≤ ‖x‖ → v x = 0)
    (hu' : ∀ p : R3, p ≠ 0 →
      (∫ r in Ioi (0:ℝ), waveBand s u r p) = (↑((2*π*‖p‖)^(-(2*s)):ℝ) : ℂ))
    (hv' : ∀ p : R3, p ≠ 0 →
      (∫ r in Ioi (0:ℝ), waveBand s v r p) = (↑((2*π*‖p‖)^(-(2*s)):ℝ) : ℂ))
    {x : R3} (hx : 1 < ‖x‖) :
    Cov141.PU (3-2*s) u 0 1 x = Cov141.PU (3-2*s) v 0 1 x := by
  let a (y : R3) := (short s u y : ℂ)
  let b (y : R3) := (short s v y : ℂ)
  have ha : Integrable a := (short_integrable hs u).ofReal
  have hb : Integrable b := (short_integrable hs v).ofReal
  have hf : 𝓕 (a-b) =ᵐ[volume] longSpectrum s v - longSpectrum s u := by
    filter_upwards [volume.ae_ne (0:R3)] with p hp
    have hn : (↑((2*π*‖p‖)^(-(2*s)):ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h := (split_spectrum hs (ne_of_eq_of_ne (hu' p hp) hn)).symm.trans
      (((hu' p hp).trans (hv' p hp).symm).trans (split_spectrum hs (ne_of_eq_of_ne (hv' p hp) hn)))
    rw [ft_sub ha hb,Pi.sub_apply,sub_eq_sub_iff_add_eq_add,add_comm (longSpectrum s v p)]
    exact h
  have hi := ((long_integrable hs v).sub (long_integrable hs u)).congr hf.symm
  have hzero : (a-b) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(continuous_norm.tendsto x).eventually_const_lt hx] with y hy
    simp [a,b,short_zero hu s hy.le,short_zero hv s hy.le]
  have hc : ContinuousAt (a-b) x := continuousAt_const.congr hzero.symm
  have he := (ha.sub hb).fourierInv_fourier_eq hi hc
  rw [hzero.self_of_nhds,Real.fourierInv_congr_ae hf,Real.fourierInv_eq_fourier_neg,
    ft_sub (long_integrable hs v) (long_integrable hs u),← Real.fourierInv_eq_fourier_neg,
    ← Real.fourierInv_eq_fourier_neg,invert_long hs,invert_long hs,sub_eq_zero] at he
  exact Complex.ofReal_injective he.symm

theorem match_reference {D : DCutoff} (hs : s ∈ Ioc (3/4:ℝ) (4/5))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (hd : UV.Normalized D ((3-2*s)/2))
    {x : R3} (hx : 1 < ‖x‖) :
    Cov141.PU (3-2*s) u 0 1 x = Cov141.PU (3-2*s) D.u 0 1 x := by
  obtain ⟨v,hv,he⟩ := reference_full hs hd
  rw [← (funext hv : (v : R3 → ℝ) = D.u)]
  exact exterior_match ⟨hs.1.le,hs.2⟩ (fun y hy => hz y (by linarith))
    (fun y hy => (hv y).trans (D.u_support y hy)) (profile_spectrum hs hn hu) he hx

end
end ConformalQFT.Lattice.Shell
