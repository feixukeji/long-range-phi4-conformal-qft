import ConformalQFT.ShellMatch
import ConformalQFT.MeshReference

/-! Change in the quadratic flow coefficient under a change of shell.
Only a compactly supported difference of squares is integrated. Its
scaling factor is exactly `L^(-ε)-1`. -/
namespace ConformalQFT.Lattice.Shell
open MeasureTheory Set ConformalPhi4 Filter Topology Flow.FC Cov141
open scoped Real FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000

def increment (p L : ℝ) (f : R3 → ℝ) (x : R3) := (L^p * f (L • x))^2 - (f x)^2

lemma refA_coordinates (D : DCutoff) (L ε : ℝ) :
    D.refA L ε = referenceA volume ((3-ε)/2) D.u L := by
  have he (p : ℝ) (x : R3) :
      PU p (D.shell : (Fin 3 → ℝ) → ℝ) 0 1 x.ofLp = PU p D.u 0 1 x := by
    unfold PU
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [D.shell_eq]
    rfl
  rw [DCutoff.refA,referenceA,referenceA,← int_R3]
  refine congrArg (36 * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
  exact congrArg₂ (· - ·) (congrArg (fun r => (L^((3-ε)/2)*r)^2) (he _ (L • x)))
    (congrArg (· ^ 2) (he _ x))

variable {p L ε s : ℝ} {D : DCutoff} {u : 𝓢(R3,ℝ)} {F : 𝓢(ℝ,ℝ)}

lemma increment_integrable (D : DCutoff) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    Integrable (increment p L (PU p D.u 0 1)) := by
  have hl := zero_lt_one.trans_le hL
  have hc := PU_cont hp D.u_cont 0 1
  have hi : Continuous (increment p L (PU p D.u 0 1)) := by unfold increment; fun_prop
  refine hi.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0:R3) 1) fun x hx => ?_)
  rw [mem_closedBall_zero_iff,not_le] at hx
  have hz : PU p D.u L⁻¹ 1 (L • x) = 0 := by
    have h := D.P_support (p/2) L⁻¹ (by positivity) (inv_le_one_of_one_le₀ hL)
      (L • x) (by rw [norm_smul_of_nonneg hl.le,inv_mul_cancel_left₀ hl.ne']; exact hx.le)
    rwa [DCutoff.P,show 2*(p/2) = p by ring] at h
  have h := D.autonomous_split hp hl (L • x)
  rw [hz,zero_add,inv_smul_smul₀ hl.ne'] at h
  rw [increment,h,← mul_assoc,← Real.rpow_add hl,add_neg_cancel,Real.rpow_zero,one_mul,sub_self]

lemma increment_difference {f g : R3 → ℝ} (hL : 1 ≤ L) (hi : Integrable (increment p L g))
    (hd : Integrable (fun x => f x ^ 2 - g x ^ 2)) :
    (∫ x, increment p L f x) - (∫ x, increment p L g x) =
      (L^(2*p-3) - 1) * ∫ x, f x ^ 2 - g x ^ 2 := by
  have hl := zero_lt_one.trans_le hL
  let d (x) := f x ^ 2 - g x ^ 2
  change Integrable d at hd
  have hi' := (hd.comp_smul hl.ne').const_mul ((L^p)^2)
  have he : increment p L f =
      ((fun x => (L^p)^2 * d (L • x)) - d) + increment p L g := by
    ext x
    simp only [Pi.add_apply,Pi.sub_apply,increment,d]
    ring
  change (∫ x, increment p L f x) - (∫ x, increment p L g x) = _ * ∫ x, d x
  rw [he,integral_add' (hi'.sub hd) hi,add_sub_cancel_right,integral_sub' hi' hd,
    integral_const_mul,Measure.integral_comp_smul_of_nonneg volume d L (hR := hl.le),
    show Module.finrank ℝ R3 = 3 by simp [R3],smul_eq_mul,Real.rpow_sub hl,
    Real.rpow_ofNat,mul_comm (2:ℝ) p,Real.rpow_mul hl.le,Real.rpow_two]
  ring

theorem coefficient_identity (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hL : 1 ≤ L)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0) (hd : UV.Normalized D ((3-2*s)/2)) :
    referenceA volume (3-2*s) u L - D.refA L (4*s-3) =
      36 * (L^(-(4*s-3)) - 1) * ∫ x in Metric.closedBall (0:R3) 1,
        PU (3-2*s) u 0 1 x ^ 2 - PU (3-2*s) D.u 0 1 x ^ 2 := by
  have hp : 1 ≤ 3-2*s := by linarith [hs.2]
  let d (x : R3) := PU (3-2*s) u 0 1 x ^ 2 - PU (3-2*s) D.u 0 1 x ^ 2
  have hc : Continuous d := ((PU_cont hp u.continuous 0 1).pow 2).sub
    ((PU_cont hp D.u_cont 0 1).pow 2)
  have he (x : R3) (hx : x ∉ Metric.closedBall (0:R3) 1) : d x = 0 := by
    rw [mem_closedBall_zero_iff,not_le] at hx
    unfold d
    rw [match_reference hs hn hu hz hd hx,sub_self]
  have hi : Integrable d := hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0:R3) 1) he)
  have h := increment_difference (f := PU (3-2*s) u 0 1) hL (increment_integrable D hp hL) hi
  rw [show 2*(3-2*s)-3 = -(4*s-3) by ring] at h
  rw [refA_coordinates,show (3-(4*s-3))/2 = 3-2*s by ring,referenceA,referenceA,
    ← mul_sub,setIntegral_eq_integral_of_forall_compl_eq_zero he,mul_assoc]
  exact congrArg (36 * ·) h

lemma normalized_low_bound (D : DCutoff) {T t : ℝ} (ht : 0 < t) (ht' : t ≤ T)
    (hp : 1 ≤ p) (x : R3) :
    |PU p (UV.bump D t ht).u 0 1 x| ≤ T^2 * D.supD [] := by
  refine int_le hp (F := fun r => (UV.bump D t ht).u (r • x)) fun r _ => ?_
  rw [UV.bump_u,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h := CD.le_supAbs D.shell_compact (WithLp.ofLp (r • x))
  rw [D.shell_eq] at h
  exact mul_le_mul (pow_le_pow_left₀ ht.le ht' 2) h (abs_nonneg _) (sq_nonneg _)

theorem coefficient_error (F : 𝓢(ℝ,ℝ)) (D : DCutoff) (T : ℝ)
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) :
    ∃ C > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ L ≥ (1:ℝ),
      ∀ u : 𝓢(R3,ℝ), (∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (profile F s ‖p‖ : ℂ)) →
      (∀ x, 1/128 ≤ ‖x‖ → u x = 0) → ∀ t ≤ T, ∀ ht : 0 < t,
      UV.Normalized (UV.bump D t ht) ((3-2*s)/2) →
      |referenceA volume (3-2*s) u L - (UV.bump D t ht).refA L (4*s-3)| ≤
        C * ((4*s-3) * Real.log L) := by
  obtain ⟨A,hA,ha⟩ := Mesh.low_derivatives F 0
  let B := T^2 * D.supD []
  let U := Metric.closedBall (0:R3) 1
  let K := (A^2 + B^2) * volume.real U
  have hk : 0 ≤ K := mul_nonneg (by positivity) measureReal_nonneg
  refine ⟨36*K+1,by positivity,fun s hs L hL u hu hz t ht' ht hd => ?_⟩
  have hp : 1 ≤ 3-2*s := by linarith [hs.2]
  have hs' : s ∈ Icc (3/4:ℝ) (4/5) := ⟨hs.1.le,hs.2⟩
  have hi : |∫ x in U, PU (3-2*s) u 0 1 x ^ 2 - PU (3-2*s) (UV.bump D t ht).u 0 1 x ^ 2| ≤ K := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
      (fun x _ => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have h := ha s hs' x
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Mesh.low_eq hs' hu] at h
    rw [abs_pow,abs_pow]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h _)
      (pow_le_pow_left₀ (abs_nonneg _) (normalized_low_bound D ht ht' hp x) _)
  have hl := zero_lt_one.trans_le hL
  have he : 0 ≤ 4*s-3 := by linarith [hs.1]
  have hw : |L^(-(4*s-3)) - 1| ≤ (4*s-3) * Real.log L := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_one_of_one_le_of_nonpos hL
      (neg_nonpos.mpr he))),Real.rpow_def_of_pos hl]
    linarith [Real.add_one_le_exp (Real.log L * -(4*s-3))]
  rw [coefficient_identity hs hL hn hu hz hd,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 36)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 36))
    hi (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg he (Real.log_nonneg hL)))).trans ?_
  linarith only [mul_nonneg he (Real.log_nonneg hL)]

end
end ConformalQFT.Lattice.Shell
