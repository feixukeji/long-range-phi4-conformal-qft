import ConformalQFT.WightmanRiesz

/-! The bicommutant contains strong integrals of the translations.
Its character measures are built in the norm topology of the algebra. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC WeakDual
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 1300000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def bicomm (s : Set (Op H)) : StarSubalgebra ℂ (Op H) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ s)

lemma mem_bicomm {s : Set (Op H)} {a : Op H} :
    a ∈ bicomm s ↔ ∀ b ∈ StarSubalgebra.centralizer ℂ s, b * a = a * b := by
  rw [← SetLike.mem_coe,bicomm,StarSubalgebra.coe_centralizer,
    StarMemClass.star_coe_eq,union_self]
  exact Iff.rfl

lemma mem_of_mem {s : Set (Op H)} {a : Op H} (ha : a ∈ s) : a ∈ bicomm s :=
  mem_bicomm.mpr fun _ hb => ((StarSubalgebra.mem_centralizer_iff ℂ).mp hb a ha).1.symm

lemma comm_bicomm {s : Set (Op H)}
    (hc : ∀ a ∈ s, ∀ b ∈ s, a*b = b*a ∧ star a*b = b*star a) (a b : bicomm s) :
    a*b = b*a := by
  have h (x : Op H) (hx : x ∈ s) : x ∈ StarSubalgebra.centralizer ℂ s :=
    (StarSubalgebra.mem_centralizer_iff ℂ).mpr fun y hy => hc y hy x hx
  have ha : a.val ∈ StarSubalgebra.centralizer ℂ s :=
    (StarSubalgebra.mem_centralizer_iff ℂ).mpr fun x hx => ⟨mem_bicomm.mp a.property _ (h x hx),
      mem_bicomm.mp a.property _ (star_mem (h x hx))⟩
  exact Subtype.ext (mem_bicomm.mp b.property _ ha)

lemma closed_bicomm (s : Set (Op H)) : IsClosed (bicomm s : Set (Op H)) :=
  Set.isClosed_centralizer _

instance complete_bicomm (s : Set (Op H)) : CompleteSpace (bicomm s) :=
  (closed_bicomm s).completeSpace_coe

abbrev Characters (s : Set (Op H)) := ↥(characterSpace ℂ (bicomm s))

def Rep (s : Set (Op H)) (v : H) [MeasurableSpace (Characters s)] (μ : Measure (Characters s)) :=
  ∀ a : bicomm s, (∫ χ, χ a ∂μ) = ⟪v,a.val v⟫_ℂ

theorem joint_measure {s : Set (Op H)} [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    (hc : ∀ a ∈ s, ∀ b ∈ s, a*b = b*a ∧ star a*b = b*star a) (v : H) :
    ∃ μ : Measure (Characters s), IsFiniteMeasure μ ∧ Rep s v μ := by
  let _ : CommRing (bicomm s) := { (inferInstance : Ring (bicomm s)) with
    mul_comm := comm_bicomm hc }
  let _ : CommCStarAlgebra (bicomm s) := { }
  exact integral_state (bicomm s).subtype v

variable {s : Set (Op H)} {v : H}

lemma eval_le (χ : Characters s) (a : bicomm s) : ‖χ a‖ ≤ ‖a.val‖ := by
  have h : ‖(1 : bicomm s)‖ ≤ 1 := (1 : Op H).opNorm_le_bound zero_le_one fun x => by simp
  exact (spectrum.norm_le_norm_mul_of_mem (CharacterSpace.apply_mem_spectrum χ a)).trans
    (mul_le_of_le_one_right (norm_nonneg _) h)

lemma eval_star (χ : Characters s) (a : bicomm s) : χ (star a) = conj (χ a) := by
  let _ : CStarAlgebra (bicomm s) := { }
  exact map_star χ a

lemma continuous_eval (a : bicomm s) : Continuous (fun χ : Characters s => χ a) :=
  (gelfandTransform ℂ (bicomm s) a).continuous

section Measure
variable [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    {μ : Measure (Characters s)} [IsFiniteMeasure μ]

lemma eval_integrable (μ : Measure (Characters s)) [IsFiniteMeasure μ] (a : bicomm s) :
    Integrable (fun χ : Characters s => χ a) μ :=
  (continuous_eval a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Rep.norm_sq (h : Rep s v μ) (a : bicomm s) :
    (∫ χ, ‖χ a‖^2 ∂μ) = ‖a.val v‖^2 := by
  have he (χ : Characters s) : ‖χ a‖^2 = RCLike.re (χ (star a * a)) := by
    rw [map_mul,eval_star]
    rw [Complex.conj_mul',← Complex.ofReal_pow]
    rfl
  simp_rw [he]
  rw [integral_re (eval_integrable μ _), h]
  change RCLike.re ⟪v, star a.val (a.val v)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]

lemma Rep.ae_nonzero (h : Rep s v μ) (f : ℕ → bicomm s)
    (hf : Tendsto (fun n => (f n).val v) atTop (𝓝 v)) :
    ∀ᵐ χ ∂μ, ∃ n, χ (f n) ≠ 0 := by
  let S := {χ : Characters s | ∀ n, χ (f n) = 0}
  have hm : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact MeasurableSet.iInter fun n => (isClosed_eq (continuous_eval _) continuous_const).measurableSet
  have hy : μ.real S ≤ 0 := by
    have ht : Tendsto (fun n => ‖v-(f n).val v‖^2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := v)).sub hf).norm.pow 2
    refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have hi : Integrable (fun χ : Characters s => ‖χ (1-f n)‖^2) μ :=
      ((continuous_eval _).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he (χ : Characters s) : S.indicator (fun _ => (1:ℝ)) χ ≤ ‖χ (1-f n)‖^2 := by
      by_cases hχ : χ ∈ S
      · simp [Set.indicator_of_mem hχ, show χ (f n) = 0 from hχ n]
      simp [Set.indicator_of_notMem hχ]
    have hl := integral_mono ((integrable_const (1:ℝ)).indicator hm) hi he
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,h.norm_sq] at hl
    exact hl
  have hz : μ S = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm hy measureReal_nonneg)
  rw [ae_iff]
  simpa only [S,not_exists,not_not,ne_eq] using hz
end Measure
end
end ConformalQFT.Spacetime.Spectral
