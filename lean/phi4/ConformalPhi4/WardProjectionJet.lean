import ConformalPhi4.WardActivityPull

/-! Scaling of the nine mixed derivatives at zero and at an arbitrary field.
The contraction statement uses vanishing of full multilinear derivatives. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℂ} {j n : ℕ}

def Vanish (f : F → ℂ) (n : ℕ) : Prop := ∀ j < n, iteratedFDeriv ℝ j f 0 = 0

lemma sharp_scale (p : Seminorm ℝ F) (D : F [×j]→L[ℝ] ℂ)
    {r : Fin j → ℝ} (hr : ∀ i, 0 < r i) (v : Fin j → F) (hv : ∀ i, p (v i) ≤ r i) :
    ENNReal.ofReal ‖D v‖ ≤ ENNReal.ofReal (∏ i, r i) * sharp p D := by
  let u (i) := (r i)⁻¹ • v i
  have hu (i) : p (u i) ≤ 1 := by
    unfold u
    rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr (hr i).le),
      inv_mul_le_iff₀ (hr i),mul_one]
    exact hv i
  have he : v = fun i => r i • u i := funext fun i => (smul_inv_smul₀ (hr i).ne' _).symm
  have hp := prod_nonneg (s := univ) fun i _ => (hr i).le
  rw [he,ContinuousMultilinearMap.map_smul_univ,norm_smul,Real.norm_of_nonneg hp,
    ENNReal.ofReal_mul hp]
  exact mul_le_mul_of_nonneg_left (sharp_eval_le _ _ hu) zero_le

theorem jet_comp (p : Seminorm ℝ F) (q : Seminorm ℝ E) (T : E →L[ℝ] F)
    (hf : ContDiff ℝ 9 f) (hs : 0 < s) (hc : ∀ v, q v ≤ 1 → p (T v) ≤ s)
    (hh : 0 ≤ h) (x : E) :
    activityJet q h (f ∘ T) x ≤ activityJet p (h*s) f (T x) := by
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [T.iteratedFDeriv_comp_right hf x (by exact_mod_cast hj'),mul_pow,mul_div_right_comm,
    ENNReal.ofReal_mul (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left (iSup_le fun u => ?_) zero_le
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have H := sharp_scale p (iteratedFDeriv ℝ j f (T x)) (r := fun _ => s) (fun _ => hs)
    (fun i => T (u i).val) (fun i => hc _ (u i).property)
  simpa only [prod_const,card_univ,Fintype.card_fin] using H

theorem jet_vanish (p : Seminorm ℝ F) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (_hh : 0 ≤ h) (hv : Vanish f n) :
    activityJet p (h*s) f 0 ≤ ENNReal.ofReal (s^n) * activityJet p h f 0 := by
  unfold activityJet
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j < n
  · simp [hv j hj,sharp]
  rw [mul_pow,mul_comm (h^j),mul_div_assoc,ENNReal.ofReal_mul (pow_nonneg hs j),mul_assoc]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hs hs'
    (le_of_not_gt hj))) zero_le

theorem zero_first (hf : ContDiff ℝ 9 f) (h₀ : ∀ x, f (-x) = f x) :
    iteratedFDeriv ℝ 1 f 0 = 0 := by
  let T := -(ContinuousLinearMap.id ℝ F)
  have he : f ∘ T = f := funext h₀
  have h := T.iteratedFDeriv_comp_right (i := 1) hf (0 : F) (by norm_num)
  rw [he,map_zero] at h
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hv := congrArg (fun D : F [×1]→L[ℝ] ℂ => D v) h
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,T,neg_apply,
    ContinuousLinearMap.id_apply,iteratedFDeriv_one_apply,map_neg] at hv
  rw [iteratedFDeriv_one_apply,zero_apply]
  linear_combination (1/2:ℂ) * hv

lemma vanish_of_constant (hf : ContDiff ℝ 9 f) (hz : f 0 = 0)
    (hn : n = 1 ∨ n = 2 ∧ ∀ x, f (-x) = f x) : Vanish f n := by
  intro j hj
  by_cases h : j = 0
  · subst j
    exact ContinuousMultilinearMap.ext fun _ => by simp [hz]
  rcases hn with rfl|⟨rfl,h₁⟩
  · omega
  rw [show j = 1 by omega]
  exact zero_first hf h₁

end

variable {f : Field σ hσ X → ℂ}

lemma shrink_jet (ho : Odd L) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (hf : Regular f) (hh : 0 ≤ h) (φ : Field σ hσ Z) :
    fieldJet h (fun ψ => f (shrinkField ho d hu ψ)) φ ≤
      fieldJet (h*(L:ℝ)^(-d)) f (shrinkField ho d hu φ) := by
  let T : Field σ hσ Z →L[ℝ] Field σ hσ X := ⟨_,continuous_shrinkField ho hu d⟩
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  obtain ⟨K,rfl⟩ := hf
  exact jet_comp _ _ T K.smooth (Real.rpow_pos_of_pos hp _)
    (fun v hv => (direction_shrinkField ho hu d v).trans
      (mul_le_of_le_one_right (by positivity) hv)) hh φ

theorem shrink_high (ho : Odd L) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (hf : Regular f) (hh : 0 ≤ h) (φ : Field σ hσ Z) :
    fieldJet (h / (L:ℝ)^(-d)) (fun ψ => f (shrinkField ho d hu ψ)) φ ≤
      fieldJet h f (shrinkField ho d hu φ) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  exact (shrink_jet ho hu hf (div_nonneg hh (Real.rpow_nonneg hp.le _)) φ).trans_eq
    (by rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne'])

theorem shrink_low (ho : Odd L) (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
    (hf : Regular f) (hh : 0 ≤ h) (hd : 0 ≤ d) {n : ℕ} (hv : Vanish f n) :
    zeroFieldNorm h (fun ψ => f (shrinkField ho d hu ψ)) ≤
      ENNReal.ofReal (((L:ℝ)^(-d))^n) * zeroFieldNorm h f := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast ho.pos
  refine (shrink_jet ho hu hf hh 0).trans ?_
  rw [map_zero]
  exact jet_vanish _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hd)) hh hv

end
end ConformalPhi4.BMS.Projection
