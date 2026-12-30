import ConformalQFT.WightmanSlab

/-! Comparison with the probability-space norm and continuity estimates
for a word when its factors vary. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {ν : Law} [IsProbabilityMeasure ν] {Δ : ℝ} {S : Moments}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Word → H}

def error (ν : Law) (u v : List Test) := ∫ φ, ‖val u φ - val v φ‖^2 ∂ν

lemma error_nonneg (ν : Law) (u v : List Test) : 0 ≤ error ν u v :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma error_int (ν : Law) [IsProbabilityMeasure ν] (u v : List Test) :
    Integrable (fun φ => ‖val u φ - val v φ‖^2) ν :=
  (memLp_two_iff_integrable_sq_norm ((val_mem ν u).sub (val_mem ν v)).1).mp
    ((val_mem ν u).sub (val_mem ν v))

lemma word_norm (hi : IsScaleInvariantField Δ ν) (hv : RealizesWords ν V) (u v : Word) :
    ‖V u - V v‖^2 ≤ error ν u.val v.val := by
  let f (φ : Config) := val u.val φ - val v.val φ
  let G (i j : Word) (φ : Config) := val i.val (timePlane.reflect φ) * val j.val φ
  have hm := timePlane.preserves hi
  have hint (i j) : Integrable (G i j) ν :=
    ((val_mem ν i.val).comp_measurePreserving hm).integrable_mul (val_mem ν j.val)
  have he : ⟪V u - V v,V u - V v⟫_ℂ = ∫ φ, f (timePlane.reflect φ) * f φ ∂ν := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hv.2,hv.2,hv.2,hv.2,
      gramWord_eq,gramWord_eq,gramWord_eq,gramWord_eq]
    change ((∫ φ, G u u φ ∂ν) - ∫ φ, G u v φ ∂ν) -
      ((∫ φ, G v u φ ∂ν) - ∫ φ, G v v φ ∂ν) = _
    rw [← integral_sub (hint u u) (hint u v),← integral_sub (hint v u) (hint v v),
      ← integral_sub ((hint u u).sub' (hint u v)) ((hint v u).sub' (hint v v))]
    exact integral_congr_ae (ae_of_all _ fun φ => by unfold f G; ring)
  have h₁ : Integrable (fun φ => ‖f φ‖^2) ν := error_int ..
  have h₂ : Integrable (fun φ => ‖f (timePlane.reflect φ)‖^2) ν :=
    hm.integrable_comp_of_integrable h₁
  have hx : ‖⟪V u - V v,V u - V v⟫_ℂ‖ ≤
      ∫ φ, (‖f (timePlane.reflect φ)‖^2 + ‖f φ‖^2)/2 ∂ν := by
    rw [he]
    refine norm_integral_le_of_norm_le ((h₂.add h₁).div_const _) (ae_of_all _ fun φ => ?_)
    rw [norm_mul]
    nlinarith [sq_nonneg (‖f (timePlane.reflect φ)‖-‖f φ‖)]
  have he' : (∫ φ, ‖f (timePlane.reflect φ)‖^2 ∂ν) = ∫ φ, ‖f φ‖^2 ∂ν := by
    have hc : Continuous (fun φ => ‖f φ‖^2) := ((val_continuous _).sub
      (val_continuous _)).norm.pow 2
    exact (integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
      (by rw [hm.map_eq])
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,
    integral_div,integral_add h₂ h₁,he'] at hx
  exact hx.trans_eq (by rw [add_self_div_two]; rfl)

omit [IsProbabilityMeasure ν] in
lemma field_sq_int (hc : HasPointwiseCorrelations ν S) (f : Test) :
    Integrable (fun φ => (φ f)^2) ν := by
  simpa [sq,Fin.prod_univ_two] using hc.integrable_moment 2 (fun _ => f)

private lemma clip_mul (x y : ℝ) {a b : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖(clip x:ℂ)*a - clip y*b‖^2 ≤ 2 * ((x-y)^2 + ‖a-b‖^2) := by
  have h : ‖(clip x:ℂ)*a - clip y*b‖ ≤ |x-y| + ‖a-b‖ := by
    rw [show (clip x:ℂ)*a - clip y*b =
      ((clip x-clip y:ℝ):ℂ)*a + clip y*(a-b) by push_cast; ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ha).trans (clip_lip _ _))
      (mul_le_of_le_one_left (norm_nonneg _) (clip_bound _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    nlinarith [sq_nonneg (|x-y|-‖a-b‖),sq_abs (x-y)])

lemma error_cons (hc : HasPointwiseCorrelations ν S) (u v : List Test) (f g : Test) :
    error ν (f :: u) (g :: v) ≤ 2 * ((∫ φ, (φ (f-g))^2 ∂ν) + error ν u v) := by
  unfold error
  have h₁ := field_sq_int hc (f-g)
  have h₂ := error_int ν u v
  rw [← integral_add h₁ h₂,← integral_const_mul]
  refine integral_mono (error_int ν _ _) ((h₁.add h₂).const_mul _) fun φ => ?_
  simp only [val_cons,map_sub]
  exact clip_mul _ _ (val_bound ..)

end
end ConformalQFT.Spacetime.Wick
