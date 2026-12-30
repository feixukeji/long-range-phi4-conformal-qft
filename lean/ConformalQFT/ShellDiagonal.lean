import ConformalQFT.ShellSmooth

/-! Uniform smoothness of the covariance at all mesh depths, and a
quadratic estimate at the diagonal, including the original lattice. -/
open MeasureTheory Set Filter Topology
open scoped Real InnerProductSpace SchwartzMap ContDiff
namespace ConformalQFT.Lattice.Shell
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1500000

def initial (s : ℝ) := zone.indicator (fun p => symbol p ^ (-s))

def spectrum (F : ℝ → ℝ) (s L : ℝ) (k : ℕ) : R3 → ℝ :=
  if k = 0 then initial s else mixture s (grid F s (L^k)) (Ioi 1)

lemma measurable_initial (s : ℝ) : Measurable (initial s) :=
  (symbol_continuous.measurable.pow_const (-s)).indicator zone_compact.measurableSet

lemma initial_angular (s : ℝ) (z : Site) : angular (initial s) (embed z) = full s z := by
  have he (p : R3) : Real.cos ⟪p,embed z⟫_ℝ = harmonic z p := by
    simp [PiLp.inner_apply,embed,harmonic,mul_comm]
  simp only [angular,initial,he,full,fourier,← Set.indicator_mul_left,
    integral_indicator zone_compact.measurableSet]

lemma initial_moments (n : ℕ) : ∃ C > (0:ℝ), ∀ s ∈ Ioo (3/4:ℝ) 1,
    Integrable (fun p => |initial s p| * ‖p‖^n) ∧ (∫ p, |initial s p| * ‖p‖^n) ≤ C := by
  obtain ⟨_,_,V,hV,hv⟩ := variance_bound
  obtain ⟨R,hR⟩ := zone_compact.isBounded.exists_norm_le
  let K := |R| + 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨V*(2*π)^3 * K^n,by positivity,fun s hs => ?_⟩
  have h := (hv s hs).2
  have hi : Integrable (initial s) := h.1.integrable_indicator zone_compact.measurableSet
  have he (p) : |initial s p| * ‖p‖^n ≤ initial s p * K^n := by
    by_cases hp : p ∈ zone
    · rw [initial,indicator_of_mem hp,abs_of_nonneg (Real.rpow_nonneg (symbol_bounds _).1 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((hR _ hp).trans ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))) _)
        (Real.rpow_nonneg (symbol_bounds _).1 _)
    · simp [initial,hp]
  have hj := hi.mul_const (K^n)
  have hf : Integrable (fun p => |initial s p| * ‖p‖^n) := by
    refine hj.mono' ((measurable_initial s).abs.mul (measurable_norm.pow_const _)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact he _
  refine ⟨hf,(integral_mono hf hj he).trans ?_⟩
  rw [integral_mul_const,initial,integral_indicator zone_compact.measurableSet]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (2*π)^3)).mp h.2.2)
    (pow_nonneg hk.le _)

lemma grid_moments (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (3/4:ℝ) (4/5), ∀ H ≥ (1:ℝ), ∀ A ⊆ Ioi (1:ℝ),
      let w := mixture s (grid F s H) A
      Integrable (fun p => |w p| * ‖p‖^n) ∧ (∫ p, |w p| * ‖p‖^n) ≤ C := by
  obtain ⟨C,hC,h₁⟩ := weighted_error F n
  obtain ⟨D,hD,h₂⟩ := weighted_profile F n
  refine ⟨C+D,add_pos hC hD,fun s hs H hH A hA => ?_⟩
  have hm : Measurable (Function.uncurry (grid F s H)) :=
    (measurable_scaledBand F.continuous.measurable s).comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  refine (mixture_moment (n := n) (show s ≤ 1 by linarith [hs.2])
    (add_pos hC hD).le hA hm (fun r hr => ?_)).2
  have hl := one_le_mul_of_one_le_of_one_le hH hr
  obtain ⟨hi,hi'⟩ := h₁ s hs (H*r) hl
  obtain ⟨hj,hj'⟩ := h₂ s hs
  let f (p : R3) := |grid F s H r p| * ‖p‖^n
  have hf : Integrable f := by
    have hg : Measurable (grid F s H r) := hm.comp measurable_prodMk_left
    refine (hi.add hj).mono' (hg.abs.mul (measurable_norm.pow_const _)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity),Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [sub_add_cancel,grid] using abs_add_le
        (grid F s H r p - profile F s ‖p‖) (profile F s ‖p‖)) (by positivity)
  refine ⟨hf,(integral_mono hf (hi.add hj) (fun p => ?_)).trans ?_⟩
  · rw [Pi.add_apply,← add_mul]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [sub_add_cancel,grid] using abs_add_le
        (grid F s H r p - profile F s ‖p‖) (profile F s ‖p‖)) (by positivity)
  · rw [integral_add' hi hj]
    exact add_le_add (hi'.trans (mul_le_of_le_one_right hC.le
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hl)) (inv_le_one_of_one_le₀ hl)))) hj'

variable {F : 𝓢(ℝ,ℝ)} {s L : ℝ}

theorem spectrum_moments (F : 𝓢(ℝ,ℝ)) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ,
      let w := spectrum F s L k
      Integrable (fun p => |w p| * ‖p‖^n) ∧ (∫ p, |w p| * ‖p‖^n) ≤ C := by
  obtain ⟨C,hC,h⟩ := initial_moments n
  obtain ⟨D,hD,h'⟩ := grid_moments F n
  refine ⟨C+D,add_pos hC hD,fun s hs L hL k => ?_⟩
  dsimp only [spectrum]
  split
  · obtain ⟨hi,hb⟩ := h s ⟨hs.1,by linarith [hs.2]⟩
    exact ⟨hi,hb.trans (le_add_of_nonneg_right hD.le)⟩
  · obtain ⟨hi,hb⟩ := h' s ⟨hs.1.le,hs.2⟩ (L^k) (one_le_pow₀ hL) _ (Subset.refl _)
    exact ⟨hi,hb.trans (le_add_of_nonneg_left hC.le)⟩

lemma measurable_spectrum (F : 𝓢(ℝ,ℝ)) (s L : ℝ) (k : ℕ) :
    Measurable (spectrum F s L k) := by
  unfold spectrum
  split
  · exact measurable_initial s
  have hm : Measurable (Function.uncurry (grid F s (L^k))) :=
    (measurable_scaledBand F.continuous.measurable s).comp
      ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  exact measurable_mixture s hm _

lemma spectrum_value (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L) (k : ℕ) (z : Site) :
    angular (spectrum F s L k) ((L^k)⁻¹ • embed z) =
      covariance F s ((3-2*s)/2) L k z := by
  by_cases hk : k = 0
  · subst k
    have hs' : s ∈ Ioo (3/4:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
    simp [spectrum,initial_angular,covariance_zero hs' F.continuous.measurable hn]
  rw [spectrum,if_neg hk]
  exact (mesh_values F ⟨hs.1.le,hs.2⟩ hL hk z).1

lemma angular_quadratic {w : R3 → ℝ} (hw : Integrable w)
    (hi : Integrable (fun p => |w p| * ‖p‖^2)) (x : R3) :
    |angular w 0 - angular w x| ≤ (∫ p, |w p| * ‖p‖^2) / (2*π)^3 * ‖x‖^2 := by
  have hc : Integrable (fun p => w p * Real.cos ⟪p,x⟫_ℝ) :=
    hw.mul_bdd (show Continuous (fun p => Real.cos ⟪p,x⟫_ℝ) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  simp only [angular,inner_zero_right,Real.cos_zero,mul_one,← sub_div,abs_div,
    abs_of_pos (by positivity : 0 < (2*π)^3), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← integral_sub hw hc,← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs,← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    mul_assoc,← mul_pow]
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p x) 2
  rw [sq_abs] at ht
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  linarith [Real.one_sub_sq_div_two_le_cos (x := ⟪p,x⟫_ℝ),sq_nonneg (⟪p,x⟫_ℝ)]

theorem wick_difference (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ), ∀ k : ℕ, ∀ z : Site,
      let Δ := (3-2*s)/2
      |covariance F s Δ L k 0 - covariance F s Δ L k z| ≤ C * ‖(L^k)⁻¹ • embed z‖^2 := by
  obtain ⟨C,hC,h⟩ := spectrum_moments F 2
  refine ⟨C/(2*π)^3,by positivity,fun s hs L hL k z => ?_⟩
  have hi := integrable_of_moments (measurable_spectrum F s L k) (fun n =>
    ((spectrum_moments F n).choose_spec.2 s hs L hL k).1)
  obtain ⟨hi',hb⟩ := h s hs L hL k
  dsimp only
  rw [← spectrum_value hn hs hL,← spectrum_value hn hs hL,
    show embed 0 = 0 by ext i; simp [embed],smul_zero]
  exact (angular_quadratic hi hi' _).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hb (by positivity)) (sq_nonneg _))

end
end ConformalQFT.Lattice.Shell
