import ConformalPhi4.Volume.Nonwinding
import ConformalPhi4.Volume.First
import ConformalPhi4.WardSourceCov
import ConformalPhi4.WardSourceParity

/-! Identification of the local source weight on the torus with the one
from the autonomous shell, including its variance and integrability. -/
open MeasureTheory ProbabilityTheory Filter
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC BMS BMS.FluctuationLaw

variable {j : E3 → ℝ} {S : Set R3} {γ : Measure Sm}

def Inside (j : E3 → ℝ) (S : Set R3) := ∀ x, j x ≠ 0 → DCutoff.euclid x ∈ S

theorem smear_local (hj : Ward1.BC j) (hS : Inside j S) :
    Measurable[MeasurableSpace.comap (observe S) inferInstance] (smearSource j) := by
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe S) inferInstance
  have hm : Measurable (observe S) := Measurable.of_comap_le le_rfl
  let T := Function.support j
  have ht : MeasurableSet T := (measurableSet_eq_fun hj.meas measurable_const).compl
  let μ : Measure T := Measure.comap Subtype.val (volume : Measure E3)
  have hμ : IsFiniteMeasure μ := by
    obtain ⟨R,hR⟩ := hj.supp
    have hb : T ⊆ Metric.closedBall 0 R := by
      intro x hx
      rw [Metric.mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun h => hx (hR x h)
    have hf : IsFiniteMeasure ((volume : Measure E3).restrict T) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hb).trans_lt
        (isCompact_closedBall (0:E3) R).measure_lt_top).ne
    have e : μ = Measure.comap (Subtype.val : T → E3) (volume.restrict T) :=
      by rw [(MeasurableEmbedding.subtype_coe ht).comap_restrict,
        show (Subtype.val : T → E3) ⁻¹' T = Set.univ from Set.eq_univ_of_forall fun x => x.property,
        Measure.restrict_univ]
    rw [e]; infer_instance
  let v (x : T) (ζ : Sm) := (ζ : E3 → ℝ) x.val
  have hm' : Measurable (Function.uncurry v) := by
    refine measurable_uncurry_of_continuous_of_measurable
      (fun ζ => (sm_cont ζ).comp continuous_subtype_val) (fun x => ?_)
    exact (measurable_pi_apply (⟨DCutoff.euclid x.val,hS _ x.property⟩ : S)).comp hm
  have hu : Measurable (fun p : Sm × T => j p.2.val * v p.2 p.1) :=
    (hj.meas.comp (measurable_subtype_coe.comp measurable_snd)).mul (hm'.comp measurable_swap)
  have he (ζ) : smearSource j ζ = ∫ x : T, j x.val * v x ζ ∂μ := by
    unfold v μ
    rw [integral_subtype_comap ht (fun y => j y * (ζ : E3 → ℝ) y)]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_left (not_ne_iff.mp hx) _
  rw [funext he]
  exact hu.stronglyMeasurable.integral_prod_right'.measurable

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {a : ℕ} {X : Finset (Site a)} {f : Site a → Grid}

theorem source_distribution (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ) (hb : Lift X f)
    (hj : Ward1.BC j) (hs : Inside j (liftedRegion P.L X f)) :
    γ.map (smearSource j) = A.J.M.P.map (smearSource j) := by
  obtain ⟨F,hF,he⟩ := (smear_local hj hs).exists_eq_measurable_comp
  rw [he,← Measure.map_map hF (measurable_observe _),
    hb.law A ha hg,Measure.map_map hF (measurable_observe _)]

theorem periodic_variance (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ) (hb : Lift X f)
    (hj : Ward1.BC j) (hs : Inside j (liftedRegion P.L X f)) :
    Var[smearSource j;γ] = ∫ x, j x * ∫ y, j y *
      D.P (scalingDimension ε) (P.L:ℝ)⁻¹ 1 (DCutoff.euclid (x-y)) := by
  rw [← variance_id_map (smearSource_measurable hj).aemeasurable,
    source_distribution A ha hg hb hj hs,variance_id_map (smearSource_measurable hj).aemeasurable,
    A.J.M.source_variance hj,A.gamma]

theorem periodic_source (A : D.Dynamics P ε) (ha : 3 ≤ a)
    (hg : ShellLaw D (scalingDimension ε) a P.L γ) (hb : Lift X f)
    (hj : Ward1.BC j) (hs : Inside j (liftedRegion P.L X f)) :
    HasGaussianLaw (smearSource j) γ ∧ ∫ ζ, smearSource j ζ ∂γ = 0 := by
  obtain ⟨h,hz,_⟩ := A.J.M.smearSource_gaussian hj
  have he := source_distribution A ha hg hb hj hs
  refine ⟨⟨by rw [he]; exact h.isGaussian_map⟩,?_⟩
  have hm := smearSource_measurable hj
  change (∫ ζ, id (smearSource j ζ) ∂γ) = 0
  rw [← integral_map (f := id) hm.aemeasurable measurable_id.aestronglyMeasurable,
    he,integral_map hm.aemeasurable measurable_id.aestronglyMeasurable]
  exact hz

def normalized (γ : Measure Sm) (j : E3 → ℝ) (ζ : Sm) : ℂ :=
  Complex.exp ((smearSource j ζ : ℂ) - (Var[smearSource j; γ] : ℂ)/2)

theorem normalized_integrable [IsProbabilityMeasure γ] (hl : HasGaussianLaw (smearSource j) γ)
    (hz : ∫ ζ, smearSource j ζ ∂γ = 0) : Integrable (normalized γ j) γ := by
  have h := (Source.factor_mean hl hz 1).1
  have he (ζ) : normalized γ j ζ = (Source.factor γ (smearSource j) 1 ζ : ℂ) := by
    simp [normalized,Source.factor,Complex.ofReal_exp]
  rw [funext he]
  exact h.ofReal

theorem normalized_local {L : ℕ} (γ : Measure Sm) (hj : Ward1.BC j)
    (hs : Inside j (region L X)) : normalized γ j ∈ localRing L X := by
  obtain ⟨F,hF,he⟩ := (smear_local hj hs).exists_eq_measurable_comp
  refine ⟨fun x => Complex.exp ((F x : ℂ) - (Var[smearSource j;γ] : ℂ)/2),by fun_prop,?_⟩
  funext ζ
  simp only [normalized,Function.comp_apply]
  rw [congrFun he ζ]; rfl

end
end ConformalPhi4.Volume
