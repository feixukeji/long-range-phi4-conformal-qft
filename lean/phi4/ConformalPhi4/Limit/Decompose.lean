import ConformalPhi4.Limit.Residual

/-! 有限单位分解。最后一项只需固定截断的点值矩。
对每个有限和先去体积，再令分解长度趋向无穷。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
open SchwartzSep (P)

def avg4 (p : E3 → ℝ) := ∫ x, |p x| * wt4 x

lemma avg4_pos (p : E3 → ℝ) : 0 ≤ avg4 p :=
  integral_nonneg fun x => mul_nonneg (abs_nonneg _) (wt4_pos x).le

def localAt (i : ℕ) (φ : Field R3) (y : E3) := φ (Smear.tr (euclid y) (dTest i))

def decompCost (j : ℕ) (φ : Field R3) (p : E3 → ℝ) :=
  dCoeff j * avg4 p + ∑ i ∈ Finset.range j, dCoeff i * avg4 (localAt i φ)

lemma decompCost_pos (j : ℕ) (φ : Field R3) (p : E3 → ℝ) :
    0 ≤ decompCost j φ p :=
  add_nonneg (mul_nonneg (dCoeff_pos j).le (avg4_pos _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (dCoeff_pos i).le (avg4_pos _))

set_option maxRecDepth 6000
variable {p : E3 → ℝ} {C : ℝ} {φ : Field R3}
  (hp : Continuous p) (hb : ∀ x, |p x| ≤ C)
  (he : ∀ f : Test, φ f = ∫ x, p x * (raw f : E3 → ℝ) x)

lemma residual_int (f : Test) (i : ℕ) : Integrable (residual f i : E3 → ℝ) :=
  (wt4_int.const_mul (dCoeff i * P R3 16 f)).mono'
    (sm_cont _).aestronglyMeasurable (ae_of_all _ fun x => residual_bound f i x)

include hp hb in
lemma residual_pair (f : Test) (i : ℕ) :
    |∫ x, p x * (residual f i : E3 → ℝ) x| ≤ dCoeff i * avg4 p * P R3 16 f := by
  have hw : Integrable (fun x => |p x| * wt4 x) := wt4_int.bdd_mul (c := C)
    hp.abs.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hb x)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.const_mul (dCoeff i * P R3 16 f))
    (ae_of_all _ fun x => ?_)).trans_eq (by rw [integral_const_mul]; unfold avg4; ring)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (residual_bound f i x) (abs_nonneg _)).trans_eq (by ring)

include he in
lemma localAt_eq (i : ℕ) (y : E3) :
    localAt i φ y = ∫ x, p x * (dyadic i : E3 → ℝ) (x-y) := by
  rw [localAt,he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change p x * dTest i (euclid x - euclid y) = _
  rw [← map_sub]; rfl

include hb he in
lemma localAt_bound (i : ℕ) (y : E3) : |localAt i φ y| ≤ C := by
  have hi : Integrable (dyadic i : E3 → ℝ) :=
    (sm_cont _).integrable_of_hasCompactSupport (dyadic_cs i)
  rw [localAt_eq he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi.comp_sub_right y).const_mul C)
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (dyadic_pos i _)]
    exact mul_le_mul_of_nonneg_right (hb _) (dyadic_pos _ _)
  rw [integral_const_mul,integral_sub_right_eq_self,dyadic_mass,mul_one]

include hp hb he in
lemma residual_conv (f : Test) (i : ℕ) :
    Integrable (fun x => p x * (cvl (dyadic i) (residual f i) : E3 → ℝ) x) ∧
    (∫ x, p x * (cvl (dyadic i) (residual f i) : E3 → ℝ) x) =
      ∫ y, localAt i φ y * (residual f i : E3 → ℝ) y := by
  let u : E3 → ℝ := residual f i
  let k : E3 → ℝ := dyadic i
  let F := fun x y => p x * (u y * k (x-y))
  have hi : Integrable k := (sm_cont _).integrable_of_hasCompactSupport (dyadic_cs i)
  have H : Integrable (Function.uncurry F) (volume.prod volume) :=
    ((residual_int f i).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hi).bdd_mul
      (c := C) (hp.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have e : (fun x => p x * (cvl (dyadic i) (residual f i) : E3 → ℝ) x) =
      fun x => ∫ y, F x y := by
    funext x
    rw [cvl_apply' (dyadic_cs i),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => congrArg (p x * ·) (mul_comm _ _))
  rw [e,integral_integral_swap H]
  refine ⟨H.integral_prod_left,integral_congr_ae (ae_of_all _ fun y => ?_)⟩
  dsimp only
  rw [localAt_eq he,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun x => by unfold F u k; ring)

include hp hb he in
theorem decompose (j : ℕ) (f : Test) :
    |φ f| ≤ decompCost j φ p * P R3 16 f := by
  have h (i : ℕ) : Continuous (localAt i φ) :=
    (Smear.fv_cont (dTest i) φ).comp euclid.continuous
  have H (i : ℕ) : |φ f| ≤ |∫ x, p x * (residual f i : E3 → ℝ) x| +
      (∑ a ∈ Finset.range i, dCoeff a * avg4 (localAt a φ)) * P R3 16 f := by
    induction i with
    | zero => simp only [residual,he,Finset.range_zero,Finset.sum_empty,zero_mul,add_zero,le_refl]
    | succ i ih =>
      obtain ⟨hi,hv⟩ := residual_conv hp hb he f i
      have hr : Integrable (fun x => p x * (residual f i : E3 → ℝ) x) :=
        (residual_int f i).bdd_mul (c := C) hp.aestronglyMeasurable (ae_of_all _ hb)
      have heq (x) : p x * (residual f (i+1) : E3 → ℝ) x = p x * (residual f i : E3 → ℝ) x -
          p x * (cvl (dyadic i) (residual f i) : E3 → ℝ) x := mul_sub ..
      simp_rw [heq,integral_sub hr hi,hv,Finset.sum_range_succ,add_mul]
      have hx := residual_pair (h i) (localAt_bound hb he i) f i
      refine ih.trans ?_
      linarith only [hx,abs_sub_abs_le_abs_sub (∫ x, p x * (residual f i : E3 → ℝ) x)
        (∫ y, localAt i φ y * (residual f i : E3 → ℝ) y)]
  rw [decompCost,add_mul]
  exact (H j).trans (add_le_add (residual_pair hp hb f j) le_rfl)

end
end ConformalPhi4.Limit
