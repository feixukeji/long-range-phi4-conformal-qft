import ConformalPhi4.Point.Annulus

/-! 定理 1.1 的全 Schwartz 指数矩。首块分配权 1/2，第 j 个差分
分配权 1/(4·2^j)。任意部分和的指数都由同一可积随机变量控制。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Limit
open Abstract (HasExp lap)
set_option maxHeartbeats 800000
variable {ν : Law} {Δ : ℝ}

def Dominated (ν : Law) (F : ℕ → Field R3 → ℝ) : Prop :=
  ∃ V : Field R3 → ℝ, Integrable V ν ∧ ∀ᵐ φ ∂ν, ∀ j, |F j φ| ≤ V φ

private lemma sum_dom {F : ℕ → Field R3 → ℝ} (hi : ∀ i, Integrable (F i) ν)
    (hp : ∀ i φ, 0 ≤ F i φ) (hs : Summable fun i => ∫ φ, F i φ ∂ν) :
    ∃ V : Field R3 → ℝ, Integrable V ν ∧
      ∀ᵐ φ ∂ν, ∀ j, ∑ i ∈ Finset.range j, F i φ ≤ V φ := by
  let V := fun φ => ∑' i, ENNReal.ofReal (F i φ)
  have hm : AEMeasurable V ν := AEMeasurable.tsum fun i => (hi i).aemeasurable.ennreal_ofReal
  have he : ∫⁻ φ, V φ ∂ν ≠ ∞ := by
    unfold V
    rw [lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hp _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hp i)) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨_, integrable_toReal_of_lintegral_ne_top hm he,?_⟩
  filter_upwards [ae_lt_top' hm he] with φ hφ
  intro j
  have hh := ENNReal.toReal_mono hφ.ne
    (ENNReal.sum_le_tsum (f := fun i => ENNReal.ofReal (F i φ)) (Finset.range j))
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i φ),ENNReal.toReal_ofReal
    (Finset.sum_nonneg (fun i _ => hp i φ))] at hh

private def p (j : ℕ) := (4 * rad j)⁻¹

private lemma p_pos (j : ℕ) : 0 < p j := inv_pos.mpr (mul_pos (by norm_num) (rad_pos _))

private lemma p_sum : Summable p := by
  unfold p rad
  simpa only [mul_inv_rev,inv_pow] using
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).mul_right (4:ℝ)⁻¹

private lemma exp_support (z y : ℝ) : Real.exp z * (1 - z + y) ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-z)) (Real.exp_pos z).le
  rwa [← Real.exp_add,show z + (y-z) = y by ring,show y-z+1 = 1-z+y by ring] at h

private lemma exp_partial (f : Test) (φ : Field R3) (j : ℕ) :
    Real.exp (φ (trunc j f)) ≤ 1 + Real.exp (φ ((2:ℝ) • trunc 0 f)) +
      ∑ i ∈ Finset.range j, p i * Real.exp (φ (amplified i f)) := by
  let z := φ (trunc j f)
  have h (k : ℕ) :
      Real.exp z * ((1-1/(2*rad k)) * (1-z) + φ (trunc k f)) ≤
      1/2 * Real.exp (φ ((2:ℝ) • trunc 0 f)) +
        ∑ i ∈ Finset.range k, p i * Real.exp (φ (amplified i f)) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,add_zero,rad,pow_zero,map_smul,smul_eq_mul]
      linarith [exp_support z (2 * φ (trunc 0 f))]
    | succ k ih =>
      have hu := mul_le_mul_of_nonneg_left (exp_support z (φ (amplified k f))) (p_pos k).le
      rw [Finset.sum_range_succ,← add_assoc]
      refine le_trans (le_of_eq ?_) (add_le_add ih hu)
      rw [rad_succ,p,amplified,band,map_smul,smul_eq_mul,map_sub]
      have := rad_pos k
      field_simp
      ring
  have ht := mul_le_mul_of_nonneg_left (exp_support z 0) (show 0 ≤ 1/(2 * rad j) by
    have := rad_pos j; positivity)
  rw [Real.exp_zero,add_zero,mul_one] at ht
  have hs : 1/(2 * rad j) ≤ 1 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by linarith [rad_ge j]) |>.trans
    norm_num
  change Real.exp z ≤ _
  have hz : φ (trunc j f) = z := rfl
  have hh := h j
  rw [hz] at hh
  linarith only [hh,ht,hs,Real.exp_pos (φ ((2:ℝ) • trunc 0 f))]

variable [IsProbabilityMeasure ν]

theorem exponential_dom (hd : 0 ≤ Δ) (hs : DScale Δ ν) (he : HasExp ν)
    (hb : LapBound ν) (f : Test) :
    Dominated ν (fun j φ => Real.exp (φ (trunc j f))) := by
  obtain ⟨B,hB⟩ := lap_amplified hd hs hb f
  let F := fun j (φ : Field R3) => p j * Real.exp (φ (amplified j f))
  have hi (j) : Integrable (F j) ν := (he _ (band_cs j f)).const_mul _
  have hp (j φ) : 0 ≤ F j φ := mul_nonneg (p_pos j).le (Real.exp_pos _).le
  have hsum : Summable fun j => ∫ φ, F j φ ∂ν := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (hp i)) (fun i => ?_)
      (p_sum.mul_right B)
    unfold F
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB i) (p_pos i).le
  obtain ⟨V,hV,h⟩ := sum_dom hi hp hsum
  have hu : HasCompactSupport ((2:ℝ) • trunc 0 f : Test) :=
    HasCompactSupport.smul_left (f := fun _ => (2:ℝ)) (trunc_cs 0 f)
  refine ⟨_,((integrable_const (1:ℝ)).add (he _ hu)).add hV,?_⟩
  filter_upwards [h] with φ hφ
  intro j
  rw [abs_of_pos (Real.exp_pos _)]
  exact (exp_partial _ _ _).trans (add_le_add le_rfl (hφ j))

theorem exp_integrable (hd : 0 ≤ Δ) (hs : DScale Δ ν) (he : HasExp ν)
    (hb : LapBound ν) (f : Test) : Integrable (fun φ => Real.exp (φ f)) ν := by
  obtain ⟨V,hV,h⟩ := exponential_dom hd hs he hb f
  refine hV.mono' (FieldBorel.cont_ev f).measurable.exp.aestronglyMeasurable ?_
  filter_upwards [h] with φ hφ
  exact le_of_tendsto ((trunc_field f φ).rexp.norm) (Eventually.of_forall hφ)

end
end ConformalPhi4.Point
