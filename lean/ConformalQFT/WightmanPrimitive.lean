import ConformalQFT.WightmanFrequency

/-! Strongly continuous unitary groups need not be norm continuous.
Their primitives are norm Lipschitz. Evaluation of a primitive which
does not vanish makes the corresponding character continuous on the
original group, by the additive cocycle identity. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 1250000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : Set (Op H)}

def StrongLine (T : ℝ → bicomm s) : Prop :=
  (∀ v : H, Continuous (fun t => (T t).val v)) ∧ T 0 = 1 ∧
    (∀ x y, T (x+y) = T x * T y) ∧ ∀ t, ‖(T t).val‖ ≤ 1

variable {T : ℝ → bicomm s}

private lemma line_int_bound (h : StrongLine T) (a b : ℝ) (v : H) :
    ‖∫ x in a..b, (T x).val v‖ ≤ |b-a| * ‖v‖ := by
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
    ((T t).val.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (h.2.2.2 t))

def primitive (h : StrongLine T) (t : ℝ) : bicomm s := by
  let F : H →ₗ[ℂ] H := {
    toFun v := ∫ x in (0:ℝ)..t, (T x).val v
    map_add' v w := by
      simp only [map_add]
      exact intervalIntegral.integral_add ((h.1 v).intervalIntegrable ..)
        ((h.1 w).intervalIntegrable ..)
    map_smul' c v := by simp only [map_smul, intervalIntegral.integral_smul,RingHom.id_apply] }
  let A : Op H := F.mkContinuous |t-0| (line_int_bound h 0 t)
  refine ⟨A,mem_bicomm.mpr fun B hb => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change B (∫ x in (0:ℝ)..t, (T x).val v) = ∫ x in (0:ℝ)..t, (T x).val (B v)
  rw [← B.intervalIntegral_comp_comm ((h.1 v).intervalIntegrable ..)]
  exact congrArg (fun f : ℝ → H => ∫ x in (0:ℝ)..t, f x) (funext fun x =>
    DFunLike.congr_fun (mem_bicomm.mp (T x).property B hb) v)

lemma primitive_apply (h : StrongLine T) (t : ℝ) (v : H) :
    (primitive h t).val v = ∫ x in (0:ℝ)..t, (T x).val v := rfl

lemma primitive_sub (h : StrongLine T) (a b : ℝ) (v : H) :
    (primitive h b - primitive h a).val v = ∫ x in a..b, (T x).val v := by
  change (primitive h b).val v - (primitive h a).val v = _
  rw [primitive_apply,primitive_apply,sub_eq_iff_eq_add']
  exact (intervalIntegral.integral_add_adjacent_intervals ((h.1 v).intervalIntegrable ..)
    ((h.1 v).intervalIntegrable ..)).symm

lemma primitive_cont (h : StrongLine T) : Continuous (primitive h) := by
  suffices h' : LipschitzWith 1 (primitive h) from h'.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro b a
  rw [dist_eq_norm,Real.dist_eq]
  simp only [NNReal.coe_one,one_mul]
  change ‖(primitive h b - primitive h a).val‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
  rw [primitive_sub]
  exact line_int_bound h a b v

lemma primitive_add (h : StrongLine T) (x y : ℝ) :
    primitive h (x+y) - primitive h x = T x * primitive h y := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  rw [primitive_sub]
  change _ = (T x).val (∫ t in (0:ℝ)..y, (T t).val v)
  rw [← (T x).val.intervalIntegral_comp_comm ((h.1 v).intervalIntegrable ..)]
  have he (t : ℝ) : (T x).val ((T t).val v) = (T (x+t)).val v := by rw [h.2.2.1]; rfl
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_left (fun t => (T t).val v),add_zero]

lemma line_cont (h : StrongLine T) (χ : Characters s) {u : ℝ}
    (hu : χ (primitive h u) ≠ 0) : Continuous (fun x => χ (T x)) := by
  have hc : Continuous (fun x => χ (primitive h x)) :=
    (map_continuous χ).comp (primitive_cont h)
  refine (((hc.comp (continuous_id.add (continuous_const (y := u)))).sub hc).div_const
    (χ (primitive h u))).congr ?_
  intro x
  change (χ (primitive h (x+u)) - χ (primitive h x)) / χ (primitive h u) = _
  rw [← map_sub,primitive_add,map_mul,mul_div_cancel_right₀ _ hu]

lemma line_unit (h : StrongLine T) (χ : Characters s) (t : ℝ) : ‖χ (T t)‖ = 1 := by
  have hb (a : ℝ) := (eval_le χ (T a)).trans (h.2.2.2 a)
  refine le_antisymm (hb t) ?_
  have he := mul_le_of_le_one_right (norm_nonneg (χ (T t))) (hb (-t))
  rwa [← norm_mul,← map_mul,← h.2.2.1,add_neg_cancel,h.2.1,map_one,norm_one] at he

def regularLine (h : StrongLine T) := {χ : Characters s | ∃ u, χ (primitive h u) ≠ 0}

lemma regularLine_open (h : StrongLine T) : IsOpen (regularLine h) := by
  simp only [regularLine,Set.ofPred_exists]
  exact isOpen_iUnion fun u => isOpen_ne_fun (continuous_eval _) continuous_const

theorem regularLine_ae [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    {v : H} {μ : Measure (Characters s)} [IsFiniteMeasure μ] (hμ : Rep s v μ)
    (h : StrongLine T) : ∀ᵐ χ ∂μ, χ ∈ regularLine h := by
  let f (n : ℕ) := (((stepSize n)⁻¹:ℝ):ℂ) • primitive h (stepSize n)
  have ht : Tendsto (fun n => (f n).val v) atTop (𝓝 v) := by
    have h' := integral_deriv (h.1 v) 0
    rw [h.2.1] at h'
    have h'' := step_slope h' (by simp)
    refine h''.congr' (Eventually.of_forall fun n => ?_)
    change _ = (((stepSize n)⁻¹:ℝ):ℂ) • (primitive h (stepSize n)).val v
    rw [Complex.coe_smul,primitive_apply]
  filter_upwards [hμ.ae_nonzero f ht] with χ hχ
  obtain ⟨n,hn⟩ := hχ
  exact ⟨stepSize n,fun he => hn (by simp [f,he])⟩

lemma regularLine_value (h : StrongLine T) {χ : Characters s} (hχ : χ ∈ regularLine h) :
    ∀ t : ℝ, χ (T t) =
      Complex.exp ((frequency (fun x => χ (T x)) * t : ℝ) * (Complex.I : ℂ)) := by
  obtain ⟨_,hu⟩ := hχ
  exact line_character (line_cont h χ hu) (by rw [h.2.1,map_one])
    (fun x y => by rw [h.2.2.1,map_mul]) (line_unit h χ)

theorem line_spectrum [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    {v : H} {μ : Measure (Characters s)} [IsFiniteMeasure μ] (hμ : Rep s v μ)
    (h : StrongLine T) : ∀ᵐ χ ∂μ, ∀ t : ℝ, χ (T t) =
      Complex.exp ((frequency (fun x => χ (T x)) * t : ℝ) * (Complex.I : ℂ)) :=
  (regularLine_ae hμ h).mono fun _ => regularLine_value h

end
end ConformalQFT.Spacetime.Spectral
