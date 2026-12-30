import ConformalQFT.ShellBand
import ConformalPhi4.PremiseCovarianceData

/-! The continuum shell satisfies the full covariance interface with one
constant before the choice of dilation and of the critical exponent. -/
namespace ConformalQFT.Lattice.Mesh.Band
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Shell DCutoff
open scoped ENNReal SchwartzMap Real FourierTransform ContDiff InnerProductSpace
open private wd_length_add_ge_two from ConformalPhi4.PremiseCovarianceData
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false

variable {F : 𝓢(ℝ,ℝ)} {u : 𝓢(R3,ℝ)} {s L : ℝ}
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (he : s ∈ Ioc (3/4:ℝ) (4/5))

def field {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : Sm :=
  ⟨f ∘ euclid,hf.comp euclid.contDiff⟩

lemma derivative {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (a : MultiIndex) (x : E3) :
    (pa a (field hf) : E3 → ℝ) x = diff _ (axes a) f (euclid x) := by
  have h := iter_word (field hf) _ (wd a).get x
  rw [List.ofFn_get,← pa_wd] at h
  rw [← h]
  let A := euclid.toContinuousLinearMap
  change iteratedFDeriv ℝ (wd a).length (f ∘ A) x _ = _
  rw [A.iteratedFDeriv_comp_right hf _
    (by exact_mod_cast (le_top : ((wd a).length:ℕ∞) ≤ ⊤))]
  rfl

lemma axis_bound (a : MultiIndex) (f : R3 → ℝ) (x : R3) :
    |diff _ (axes a) f x| ≤ ‖iteratedFDeriv ℝ (wd a).length f x‖ := by
  simpa only [diff,Real.norm_eq_abs,axes_norm,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ (wd a).length f x).le_opNorm (axes a)

include he in
lemma positive (F : 𝓢(ℝ,ℝ)) (L : ℝ) (S : Finset E3) (r : E3 → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, r x*r y*band F s L (euclid (x-y)) := by
  let w := mixture s (target F s) (Ioc 1 L)
  have hm : Measurable w := measurable_mixture s (measurable_target F s) _
  have hp (p) : 0 ≤ w p := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.1.le) _)
      (profile_nonneg (s := s) ⟨by linarith [he.1],by linarith [he.2]⟩ F _)
  have hi (n : ℕ) : Integrable (fun p => |w p| * ‖p‖^n) :=
    ((target_estimate F n).choose_spec.2 s ⟨he.1.le,he.2⟩ (Ioc 1 L) Ioc_subset_Ioi_self).2.1
  have h := sq_nonneg ‖∑ x ∈ S, r x • Spectral.vector hm hp hi x‖
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [sum_inner] at h
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,
    Spectral.vector_pair] at h
  simpa only [mul_assoc,mul_left_comm,Finset.mul_sum] using! h

include hu hz he in
lemma integral_bound (hl : 1 ≤ L) {n : ℕ} (a : Fin n → R3) (ha : ∀ i, ‖a i‖ = 1) :
    (∫ x : E3, |diff _ a (band F s L) (euclid x)|) ≤
      (plain F n).choose * Schur.row_bound.choose * (if 2 ≤ n then 1 else L^(2*s)) := by
  let f := diff _ a (band F s L)
  have hc : Continuous f :=
    ((contDiff_infty.mp (smooth F he L) n).continuous_iteratedFDeriv le_rfl).eval continuous_const
  have hb (y : R3) : |f y| ≤ (plain F n).choose * Schur.reach (0-y)^(-(3-2*s+(n:ℝ))) := by
    have h : |f y| ≤ ‖iteratedFDeriv ℝ n (band F s L) y‖ := by
      simpa only [f,diff,Real.norm_eq_abs,ha,Finset.prod_const_one,mul_one] using
        (iteratedFDeriv ℝ n (band F s L) y).le_opNorm a
    refine (h.trans (decay hu hz he _ _ _)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (Schur.reach_one _)) ?_
        (by linarith [he.2,Nat.cast_nonneg (α := ℝ) n])) (plain F n).choose_spec.1.le)
    rw [Schur.reach,zero_sub,norm_neg]
    exact max_le_max le_rfl (by linarith [norm_nonneg y])
  have hs (y : R3) (hy : 41*L < ‖0-y‖) : f y = 0 := by
    rw [zero_sub,norm_neg] at hy
    have h : band F s L =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [(continuous_norm.tendsto y).eventually_const_lt
        (show L < ‖y‖ by linarith)] with z hz' using support hu hz he _ hz'.le
    exact (diff_congr a h).trans (by simp [diff])
  have h := Schur.row_bound.choose_spec.2 s he L hl n _ (plain F n).choose_spec.1.le 0 f hc hb hs
  exact ((PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    euclid.toHomeomorph.measurableEmbedding (fun y => |f y|)).trans_le h.2

include hu hz he in
lemma scaled (hl : 1 ≤ L) (x : R3) (hx : x ≠ 0) :
    |L^(3-2*s) * band F s L (L • x)| ≤ (plain F 0).choose * ‖x‖^(-(3-2*s)) := by
  have hp := zero_lt_one.trans_le hl
  have h := decay hu hz he 0 L (L • x)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,add_zero] at h
  have hn : 0 < ‖L • x‖ := norm_pos_iff.mpr (smul_ne_zero hp.ne' hx)
  have hb := Real.rpow_le_rpow_of_nonpos hn (le_max_right 1 _) (by linarith [he.2] : -(3-2*s) ≤ 0)
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)]
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hb (plain F 0).choose_spec.1.le)) (by positivity)).trans_eq ?_
  rw [norm_smul_of_nonneg hp.le,Real.mul_rpow hp.le (norm_nonneg _),mul_left_comm,
    ← mul_assoc (L^(3-2*s)),← Real.rpow_add hp,add_neg_cancel,Real.rpow_zero,one_mul]

def D (F : 𝓢(ℝ,ℝ)) (a : MultiIndex) := (plain F (wd a).length).choose
def J (F : 𝓢(ℝ,ℝ)) (a : MultiIndex) := (low_derivatives F (wd a).length).choose

theorem covariance_data (F : 𝓢(ℝ,ℝ)) (σ : ℕ) :
    ∃ K > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) (1/5), ∀ u : 𝓢(R3,ℝ),
    (∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F (power ε) ‖p‖ : ℂ)) →
    (∀ x, 1/128 ≤ ‖x‖ → u x = 0) → ∀ L : ℕ, 1 ≤ (L:ℝ) →
    ∃ d : CovarianceData K σ L ε, d.cov = continuumCov F (power ε) ∧
      ((d.Γ : E3 → ℝ) = band F (power ε) L ∘ euclid) ∧
      ∃ M : FluctuationLaw d, Gaussian (band F (power ε) L) M.P := by
  let S := (mi σ).filter (· ≠ 0)
  let M := Schur.row_bound.choose
  let B := (plain F 0).choose
  let I := ∑ a ∈ S, ∑ b ∈ S, D F (a+b)*M
  let O := ∑ a ∈ S, D F (a+a)
  let T := ∑ a ∈ mi 2, J F a
  let K := B + B*M + I + O + T
  have hM : 0 ≤ M := zero_le_one.trans Schur.row_bound.choose_spec.1
  have hB : 0 < B := (plain F 0).choose_spec.1
  have hd (a) : 0 ≤ D F a := (plain F _).choose_spec.1.le
  have hj (a) : 0 ≤ J F a := (low_derivatives F _).choose_spec.1.le
  have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hd _) hM
  have hO : 0 ≤ O := Finset.sum_nonneg fun _ _ => hd _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => hj _
  have h₀ := mul_nonneg hB.le hM
  have hb : B ≤ K := by unfold K; linarith
  refine ⟨K,hB.trans_le hb,?_⟩
  intro ε hε u hu hz L hl
  let s := power ε
  have he := power_interval hε
  have hs : s ∈ Icc (3/4:ℝ) (4/5) := ⟨he.1.le,he.2⟩
  let Γ := field (smooth F he L)
  let C := field (limit_smooth F hs (Subset.refl (Ioi 1)))
  have hdim : 3 - 2*s = (3-ε)/2 := by unfold s power; ring
  have hc (i x) : (C : E3 → ℝ) (reflectE i x) = (C : E3 → ℝ) x :=
    limit_isometry hu he _ (Subset.refl _) (reflectCoordIso i) (euclid x)
  let d : CovarianceData K σ L ε := by
    refine ⟨Γ,C,C,positive he F L,fun i x =>
      limit_isometry hu he _ Ioc_subset_Ioi_self (reflectCoordIso i) (euclid x),
      fun x hx => support hu hz he _ hx,?_,?_,?_,?_,?_,hc,hc,?_,?_⟩
    · refine LE.le.trans (b := I) (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_)
        (by unfold K; linarith)
      simp only [Γ,derivative]
      have h := integral_bound hu hz he hl (axes (a+b)) (axes_norm _)
      rw [if_pos (wd_length_add_ge_two (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2),
        mul_one] at h
      exact h
    · refine LE.le.trans (b := O) (Finset.sum_le_sum fun a _ => ?_) (by unfold K; linarith)
      rw [show Γ = _ from rfl,derivative]
      exact (axis_bound _ _ _).trans ((plain F _).choose_spec.2 _ he _ _)
    · have h := integral_bound hu hz he hl (n := 0) Fin.elim0 (fun i => Fin.elim0 i)
      simp only [diff,iteratedFDeriv_zero_apply,show ¬ 2 ≤ (0:ℕ) by decide,
        if_false] at h
      rw [show (3+ε)/2 = 2*power ε by unfold power; ring]
      exact h.trans (mul_le_mul_of_nonneg_right (by change B*M ≤ K; unfold K; linarith)
        (by positivity))
    · have h := (plain F 0).choose_spec.2 _ he L (euclid 0)
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans hb)
    · intro x
      change low F s (euclid x) = band F s L (euclid x) + _ * low F s (euclid ((L:ℝ)⁻¹ • x))
      rw [map_smul,neg_div,← hdim]
      exact Band.split hu he hl _
    · intro a ha x _
      have ha' := (Finset.single_le_sum (f := J F) (fun i _ => hj i) ha).trans
        (show T ≤ K by unfold K; linarith)
      have h : |(pa a C : E3 → ℝ) x| ≤ K := by
        rw [show C = _ from rfl,derivative]
        exact (axis_bound _ _ _).trans (((low_derivatives F _).choose_spec.2 _ hs _).trans ha')
      exact ⟨h,h⟩
    · intro x hx _
      change |(L:ℝ)^((3-ε)/2)*band F s L (euclid ((L:ℝ) • x))| ≤ K*‖euclid x‖^(-(3-ε)/2)
      rw [map_smul,neg_div,← hdim]
      exact (scaled hu hz he hl (euclid x) (map_ne_zero_iff _ euclid.injective |>.mpr hx)).trans
        (mul_le_mul_of_nonneg_right hb (by positivity))
  obtain ⟨P,hP⟩ := limit_law F hs (show Ioc 1 (L:ℝ) ⊆ Ioi 1 from Ioc_subset_Ioi_self)
  exact ⟨d,rfl,rfl,⟨P,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2⟩,hP⟩

end
end ConformalQFT.Lattice.Mesh.Band
