import ConformalQFT.SpinOrderField
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Equality of the free and plus states at zero magnetization. -/

namespace ConformalQFT.Lattice
open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace SpinOrder
noncomputable section

variable {π π' : State}

private def truncate (f : Spin → ℝ) (hf : Continuous f) (n : ℕ) : Spin →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun σ => max (-(n:ℝ)) (min (f σ) n))
    (continuous_const.max (hf.min continuous_const)) n fun σ => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (neg_le_self (Nat.cast_nonneg n)) (min_le_right _ _)⟩

private lemma truncate_limit {f : Spin → ℝ} (hf : Continuous f) (hi : Integrable f π) :
    Tendsto (fun n => ∫ σ, truncate f hf n σ ∂π) atTop (𝓝 (∫ σ, f σ ∂π)) := by
  refine tendsto_integral_of_dominated_convergence (fun σ => ‖f σ‖)
    (fun n => (truncate f hf n).continuous.aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun σ => ?_
    change ‖max (-(n : ℝ)) (min (f σ) n)‖ ≤ ‖f σ‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    have hn := Nat.cast_nonneg (α := ℝ) n
    exact ⟨le_max_of_le_right (le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans hn)),
      max_le ((neg_nonpos.mpr hn).trans (abs_nonneg _)) ((min_le_left _ _).trans (le_abs_self _))⟩
  · refine ae_of_all _ fun σ => tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f σ|] with n hn
    change f σ = max (-(n : ℝ)) (min (f σ) n)
    rw [min_eq_left (abs_le.mp hn).2, max_eq_right (abs_le.mp hn).1]

lemma Ordered.integral (ho : Ordered π π') {f : Spin → ℝ} (hf : Continuous f)
    (hm : Monotone f) (hi : Integrable f π) (hi' : Integrable f π') :
    (∫ σ, f σ ∂π) ≤ ∫ σ, f σ ∂π' := by
  refine le_of_tendsto_of_tendsto (truncate_limit hf hi) (truncate_limit hf hi')
    (Eventually.of_forall fun n => ho (truncate f hf n) ?_)
  exact fun _ _ h => max_le_max le_rfl (min_le_min (hm h) le_rfl)

/-- Adding or subtracting the observable from an increasing linear function
gives two increasing tests with complementary inequalities. -/
private lemma sandwich (ho : Ordered π π') (f L : Spin → ℝ) (hf : Continuous f) (hL : Continuous L)
    (hi : Integrable f π) (hi' : Integrable f π')
    (hl : Integrable L π) (hl' : Integrable L π')
    (he : (∫ σ, L σ ∂π) = ∫ σ, L σ ∂π')
    (h : ∀ x y, x ≤ y → |f y - f x| ≤ L y - L x) :
    (∫ σ, f σ ∂π) = ∫ σ, f σ ∂π' := by
  have ha : Monotone (fun σ => L σ + f σ) := by
    intro x y hxy
    dsimp only
    linarith [(abs_le.mp (h x y hxy)).1]
  have hb : Monotone (fun σ => L σ - f σ) := by
    intro x y hxy
    dsimp only
    linarith [(abs_le.mp (h x y hxy)).2]
  have h₁ := ho.integral (hL.add hf) ha (hl.add hi) (hl'.add hi')
  have h₂ := ho.integral (hL.sub hf) hb (hl.sub hi) (hl'.sub hi')
  rw [integral_add' hl hi, integral_add' hl' hi', he] at h₁
  rw [integral_sub' hl hi, integral_sub' hl' hi', he] at h₂
  linarith

def Centered (π : State) : Prop :=
  ∀ i, Integrable (fun σ => σ i) π ∧ (∫ σ, σ i ∂π) = 0

lemma centered_of_invariant
    (ht : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hi : Integrable (fun σ => σ 0) π) (hz : (∫ σ, σ 0 ∂π) = 0) : Centered π := by
  intro i
  have h := ht i
  have he := integral_map (μ := π) h.measurable.aemeasurable
    (f := fun σ : Spin => σ 0) (measurable_pi_apply _).aestronglyMeasurable
  rw [h.map_eq, hz] at he
  simpa only [Function.comp_def, zero_add] using
    And.intro (h.integrable_comp_of_integrable hi) he.symm

variable {I : Finset Site}

private def lin (a : I → ℝ) (σ : Spin) := ∑ i, a i * σ i.val

private lemma lin_cont (a : I → ℝ) : Continuous (lin a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i.val)

private lemma lin_centered (hc : Centered π) (a : I → ℝ) :
    Integrable (lin a) π ∧ (∫ σ, lin a σ ∂π) = 0 := by
  have hi (i : I) := (hc i.val).1.const_mul (a i)
  unfold lin
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hc i.val).2, mul_zero]

variable [IsProbabilityMeasure π] [IsProbabilityMeasure π']

private lemma test_eq (ho : Ordered π π') (hc : Centered π) (hc' : Centered π')
    (a : I → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ t, |f t| ≤ 1) (hd : ∀ t u, |f t - f u| ≤ |t-u|) :
    (∫ σ, f (lin a σ) ∂π) = ∫ σ, f (lin a σ) ∂π' := by
  let b := fun i => |a i|
  have hF : Continuous (fun σ => f (lin a σ)) := hf.comp (lin_cont a)
  have hi (μ : State) [IsProbabilityMeasure μ] : Integrable (fun σ => f (lin a σ)) μ :=
    (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable (ae_of_all _ fun σ =>
      (Real.norm_eq_abs _).trans_le (hb _))
  obtain ⟨hl, he⟩ := lin_centered hc b
  obtain ⟨hl', he'⟩ := lin_centered hc' b
  refine sandwich ho _ _ hF (lin_cont b) (hi π) (hi π') hl hl' (he.trans he'.symm)
    fun x y hxy => (hd _ _).trans ?_
  unfold lin
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hxy i.val))]

private lemma char_eq (ho : Ordered π π') (hc : Centered π) (hc' : Centered π') (a : I → ℝ) :
    (∫ σ, Complex.exp (lin a σ * Complex.I) ∂π) =
      ∫ σ, Complex.exp (lin a σ * Complex.I) ∂π' := by
  have hi (μ : State) [IsProbabilityMeasure μ] :
      Integrable (fun σ => Complex.exp (lin a σ * Complex.I)) μ := by
    have hf := ((Complex.continuous_ofReal.comp (lin_cont a)).mul
      (continuous_const (y := Complex.I))).cexp
    exact (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun σ => (Complex.norm_exp_ofReal_mul_I _).le)
  apply Complex.ext
  · have h := test_eq ho hc hc' a Real.cos Real.continuous_cos Real.abs_cos_le_one
      Real.abs_cos_sub_cos_le
    have he := integral_re (hi π)
    have he' := integral_re (hi π')
    simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at he he'
    exact he.symm.trans (h.trans he')
  · have h := test_eq ho hc hc' a Real.sin Real.continuous_sin Real.abs_sin_le_one
      Real.abs_sin_sub_sin_le
    have he := integral_im (hi π)
    have he' := integral_im (hi π')
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at he he'
    exact he.symm.trans (h.trans he')

/-- Ordered probability measures with centered integrable coordinates
coincide, by uniqueness on each finite-coordinate projection. -/
theorem Ordered.eq (ho : Ordered π π') (hc : Centered π) (hc' : Centered π') : π = π' := by
  classical
  refine IsProjectiveLimit.unique (P := fun I => π'.map I.restrict) ?_ (fun _ => rfl)
  intro I
  change π.map I.restrict = π'.map I.restrict
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let a (i : I) := L (Pi.single i 1)
  have hL (σ : Spin) : L (I.restrict σ) = lin a σ := by
    have he : I.restrict σ = ∑ i : I, σ i.val • (Pi.single i 1 : I → ℝ) := by
      funext i
      simp [Finset.restrict, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [he, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hr : Measurable (fun σ : Spin => I.restrict σ) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  rw [charFunDual_apply, charFunDual_apply, integral_map hr.aemeasurable (by fun_prop),
    integral_map hr.aemeasurable (by fun_prop)]
  simp only [hL]
  exact char_eq ho hc hc' a

end
end SpinOrder

open SpinOrder

/-- Zero magnetization identifies the translation-invariant plus state
with the translation-invariant free state. -/
theorem free_of_zero_mean {s g m : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hg : 0 < g) {π π' : State}
    (hp : Free s g m π) (hp' : Plus s g m π')
    (ht : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π' π')
    (ht' : ∀ a : Site, MeasurePreserving (fun σ : Spin => fun z => σ (z+a)) π π)
    (hz : ∫ σ, σ 0 ∂π' = 0) : π' = π := by
  have : IsProbabilityMeasure π := hp.1
  have : IsProbabilityMeasure π' := hp'.choose_spec.2.1
  obtain ⟨hi, he⟩ := free_mean hs hg hp
  exact ((free_plus hs hg hp hp').eq (centered_of_invariant ht' hi he)
    (centered_of_invariant ht (plus_moment hs hg hp') hz)).symm

end ConformalQFT.Lattice
