import ConformalQFT.WightmanRay

/-! Integration by parts on configuration space turns the derivative of
a smeared holomorphic orbit into a continuous derivative of its test.
This gives a tempered vector-valued boundary distribution. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1350000
attribute [local instance] sites_haar
variable {n p : ℕ} {C t : ℝ} {v : Sites n}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {F : ℂ → Sites n → H}

def testDeriv (v : Sites n) : Kernel n →L[ℂ] Kernel n :=
  (SchwartzMap.evalCLM ℂ (Sites n) ℂ v).comp (SchwartzMap.fderivCLM ℂ (Sites n) ℂ)

def boundaryDeriv (v : Sites n) : Kernel n →L[ℂ] Kernel n := -Complex.I • testDeriv v

def rayIntegral (F : ℂ → Sites n → H) (f : Kernel n) (t : ℝ) :=
  ∫ x, f x • F (height t) x

variable (ha : ∀ x w, 0 < w.im → DifferentiableAt ℂ (fun u => F u x) w)
    (hc : ∀ w : ℂ, 0 < w.im → Continuous (F w))
    (hs : ∀ (w : ℂ), 0 < w.im → ∀ (s : ℝ) x, F (w+s) x = F w (x+s • v))
    (hb : ∀ w ∈ stripBox, ∀ x, w.im^p * ‖F w x‖ ≤ C * weight p x)

omit [CompleteSpace H] [NormedSpace ℂ H] in
include hb in
lemma ray_bound (ht : t ∈ Ioc (0:ℝ) 1) (x : Sites n) :
    ‖F (height t) x‖ ≤ C/t^p * weight p x := by
  have hp := ht.1
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  simpa using hb _ (height_box ht) x

omit [CompleteSpace H] in
include hc hb in
lemma ray_integrable (ht : t ∈ Ioc (0:ℝ) 1) (f : Kernel n) :
    Integrable (fun x => f x • F (height t) x) :=
  poly_integrable f (hc _ (height_box ht).1).aestronglyMeasurable (ray_bound hb ht)

include ha hc hs hb

omit [CompleteSpace H] in
lemma ray_differential (f : Kernel n) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (rayIntegral F f) (rayIntegral F (boundaryDeriv v f) t) t := by
  have h₀ := ht.1
  have hm := ray_cont_meas ha hc hs h₀
  have hI := ray_integrable hc hb ht
  have hi : Integrable (fun x => f x • rayDeriv F t x) :=
    poly_integrable f hm (ray_control ha hb ht (Metric.mem_ball_self (by positivity)))
  have he : (∫ x, f x • rayDeriv F t x) = -∫ x, testDeriv v f x • F (height t) x := by
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.lsmul ℝ ℂ) (v := v)
      (f := ⇑f) (f' := ⇑(testDeriv v f)) (g := F (height t)) (g' := rayDeriv F t)
      (hI _) hi (hI _) (fun x _ => (f.hasFDerivAt x).hasLineDerivAt v)
      (fun x _ => space_deriv ha hs h₀ x)
  let G (r : ℝ) (x : Sites n) := f x • F (height r) x
  let G' (r : ℝ) (x : Sites n) := f x • Complex.I • rayDeriv F r x
  have hd : HasDerivAt (rayIntegral F f) (∫ x, G' t x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (bound := fun x => cost C p t * (weight p x * ‖f x‖))
      (Metric.ball_mem_nhds t (by positivity : 0 < t/4)) ?_ (hI f)
      (f.continuous.aestronglyMeasurable.smul (hm.const_smul Complex.I))
      ?_ ((weight_int p f).const_mul _) ?_).2
    · filter_upwards [lt_mem_nhds h₀] with r hr
      exact f.continuous.aestronglyMeasurable.smul
        (hc (height r) (by simpa using hr)).aestronglyMeasurable
    · refine ae_of_all _ fun x u hu => ?_
      dsimp only [G']
      rw [norm_smul,norm_smul,Complex.norm_I,one_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_right (ray_control ha hb ht hu _) (norm_nonneg _)).trans_eq
        (mul_assoc ..)
    refine ae_of_all _ fun x u hu => ?_
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    exact (height_deriv ha (by linarith : 0 < u) x).const_smul (f x)
  have h' : (∫ x, G' t x) = rayIntegral F (boundaryDeriv v f) t := by
    have hD (x) : boundaryDeriv v f x = -Complex.I • testDeriv v f x := rfl
    simp only [G',smul_comm (f _) Complex.I,integral_smul,he,smul_neg,rayIntegral,
      hD,smul_assoc,neg_smul,integral_neg]
  rwa [h'] at hd

lemma ray_limit : ∃ L : Kernel n →L[ℂ] H, ∀ f,
    Tendsto (rayIntegral F f) (𝓝[>] 0) (𝓝 (L f)) := by
  refine Jet.continuous_limit (C := C) (p := p) (boundaryDeriv v)
    (fun f _ ht => ray_differential ha hc hs hb f ht) ?_ ?_ ?_
  · intro f t ht
    have hp := ht.1
    rw [← le_div_iff₀' (by positivity)]
    exact (poly_bound f (ray_bound hb ht)).trans_eq (div_mul_eq_mul_div ..)
  · intro f g t ht
    simp only [rayIntegral,add_apply,add_smul]
    exact integral_add (ray_integrable hc hb ht f) (ray_integrable hc hb ht g)
  intro c f t _
  simp only [rayIntegral,smul_apply,smul_assoc,integral_smul]

end
end ConformalQFT.Spacetime.Wick
