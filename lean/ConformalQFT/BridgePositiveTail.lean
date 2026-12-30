import ConformalQFT.BridgePositiveNear

/-! A positive representation of the profile tail. The Stieltjes
identities at radii one and four show that the transverse interval
`(0,4]` carries at least half the mass, uniformly in the exponent. -/
namespace ConformalQFT.Lattice.Shell.Bridge
open MeasureTheory Set Filter Topology ConformalPhi4
open scoped Real SchwartzMap
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
set_option Elab.async false

variable {F : 𝓢(ℝ,ℝ)} {s r : ℝ}

private def weight (s t : ℝ) := flat s t / (radial 1 t)^2
private def joint (F : ℝ → ℝ) (s t x : ℝ) := flat s t * x * F (x * radial 1 t)^2
def tail (F : ℝ → ℝ) (r : ℝ) := ∫ x in Ioi r, x * F x^2

private lemma weight_pos (hs : s ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    0 < weight s t :=
  div_pos (flat_pos hs ht) (sq_pos_of_pos (Real.sqrt_pos.mpr (by positivity)))

private lemma half_mass (hs : s ∈ Icc (3/4:ℝ) (4/5)) :
    1/2 ≤ ∫ t in Ioc (0:ℝ) 4, weight s t := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨hi,he⟩ := flat_integral hs' one_pos
  rw [one_pow,Real.one_rpow] at he
  obtain ⟨hk,hk'⟩ := flat_integral hs' (by norm_num : (0:ℝ) < 4)
  have h₁ : (∫ t in Ioi (4:ℝ), weight s t) ≤
      ∫ t in Ioi (4:ℝ), 2 * (flat s t / (radial 4 t)^2) := by
    have sub : Ioi (4:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
    refine setIntegral_mono_on (hi.mono_set sub) ((hk.mono_set sub).const_mul 2)
      measurableSet_Ioi fun t (ht : 4 < t) => ?_
    change flat s t / (radial 1 t)^2 ≤ 2 * (flat s t / (radial 4 t)^2)
    simp only [radial,Real.sq_sqrt (by positivity : 0 ≤ (1:ℝ)^2+t^2),
      Real.sq_sqrt (by positivity : 0 ≤ (4:ℝ)^2+t^2)]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hp := flat_pos hs' (by linarith : 0 < t)
    have h : 4^2+t^2 ≤ 2*(1^2+t^2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  have h₂ : (∫ t in Ioi (4:ℝ), flat s t / (radial 4 t)^2) ≤ (4^2:ℝ)^(-s) := by
    rw [← hk']
    refine setIntegral_mono_set hk (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht => div_nonneg (flat_pos hs' ht).le (sq_nonneg _)) ?_
    exact ae_of_all _ fun _ h => lt_trans (by norm_num : (0:ℝ) < 4) h
  have h₃ : (4^2:ℝ)^(-s) ≤ 1/4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4^2)
      (by linarith [hs.1] : -s ≤ -(1/2:ℝ))).trans_eq ?_
    rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,Real.sqrt_sq (by norm_num),one_div]
  rw [integral_const_mul,unit_split (f := weight s) he (by norm_num : (0:ℝ) ≤ 4)] at h₁
  linarith

private lemma joint_int (hs : s ∈ Ioo (0:ℝ) 1) (hn : (∫ x in Ioi (0:ℝ), x * F x^2) = 1) :
    Integrable (Function.uncurry (joint F s))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hv (t : ℝ) : (∫ x in Ioi (0:ℝ), joint F s t x) = weight s t :=
    length_identity hn (Real.sqrt_pos.mpr (by positivity)) _
  have hm : Measurable (Function.uncurry (joint F s)) := by
    unfold Function.uncurry joint flat radial
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      Integrable.of_integral_ne_zero ((hv t).trans_ne (weight_pos hs ht).ne')
  refine (flat_integral hs one_pos).1.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      (hv t).symm.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_))
  exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (flat_pos hs ht).le (le_of_lt hx))
    (sq_nonneg _))).symm

private lemma vertical (F : 𝓢(ℝ,ℝ)) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ray s (profile F s) x = ∫ t in Ioi (0:ℝ), joint F s t x := by
  have h := integral_comp_mul_left_Ioi' (fun u => flat s u * F (radial x u)^2) 0 hx
  rw [mul_zero,smul_eq_mul] at h
  rw [ray,profile,← h,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have he := radial_scale hx 1 t
  rw [mul_one] at he
  rw [joint,flat_scale s hx,he,Real.rpow_sub_one hx.ne']
  have hn := (Real.rpow_pos_of_pos hx (2*s)).ne'
  field_simp

private lemma horizontal (F : 𝓢(ℝ,ℝ)) (s r t : ℝ) :
    (∫ x in Ioi r, joint F s t x) = weight s t * tail F (r * radial 1 t) := by
  have hp : 0 < radial 1 t := Real.sqrt_pos.mpr (by positivity)
  rw [weight,tail,← integral_comp_mul_right_Ioi' (fun x => x * F x^2) r hp,
    smul_eq_mul,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  unfold joint
  field_simp

theorem tail_lower (hs : s ∈ Icc (3/4:ℝ) (4/5)) (hn : (∫ x in Ioi (0:ℝ), x * F x^2) = 1)
    (hr : 0 < r) :
    1/2 * tail F (5*r) ≤ ∫ x in Ioi r, ray s (profile F s) x := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hi : Integrable (Function.uncurry (joint F s))
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi r))) :=
    (joint_int hs' hn).mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioi_subset_Ioi hr.le) le_rfl))
  have hp (t x : ℝ) (ht : 0 < t) (hx : 0 < x) : 0 ≤ joint F s t x :=
    mul_nonneg (mul_nonneg (flat_pos hs' ht).le hx.le) (sq_nonneg _)
  have hw : IntegrableOn (weight s) (Ioi 0) := (flat_integral hs' one_pos).1
  have ht : 0 ≤ tail F (5*r) := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg ((by positivity : (0:ℝ) ≤ 5*r).trans (le_of_lt hx)) (sq_nonneg _)
  have hf : IntegrableOn (fun x => x * F x^2) (Ioi 0) :=
    Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  have hrow : IntegrableOn (fun t => ∫ x in Ioi r, joint F s t x) (Ioi 0) :=
    hi.integral_prod_left
  have he : (∫ x in Ioi r, ray s (profile F s) x) =
      ∫ t in Ioi (0:ℝ), ∫ x in Ioi r, joint F s t x := by
    rw [integral_integral_swap hi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => vertical F s (hr.trans hx)
  rw [he]
  refine (mul_le_mul_of_nonneg_right (half_mass hs) ht).trans ?_
  rw [← integral_mul_const]
  refine le_trans ?_ (setIntegral_mono_set (s := Ioc 0 4) hrow
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t h =>
      setIntegral_nonneg measurableSet_Ioi fun x hx => hp t x h (hr.trans hx))
    (ae_of_all _ fun _ hx => hx.1))
  refine setIntegral_mono_on ((hw.mono_set Ioc_subset_Ioi_self).mul_const _)
    (hrow.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
  rw [horizontal]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos hs' ht.1).le
  have hb : radial 1 t ≤ 5 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,by nlinarith [ht.1,ht.2]⟩
  have h₀ : 0 ≤ r * radial 1 t := mul_nonneg hr.le (Real.sqrt_nonneg _)
  have h₁ : r * radial 1 t ≤ 5*r := (mul_le_mul_of_nonneg_left hb hr.le).trans_eq (mul_comm ..)
  exact setIntegral_mono_set (hf.mono_set (Ioi_subset_Ioi h₀))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx =>
      mul_nonneg (h₀.trans (le_of_lt hx)) (sq_nonneg _))
    (ae_of_all _ fun _ hx => h₁.trans_lt hx)

end
end ConformalQFT.Lattice.Shell.Bridge
