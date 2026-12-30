import ConformalPhi4.WardBoxGas
import ConformalPhi4.Volume.MarkInput

/-! Change of scale for a source and the exact Gaussian prefactor.
The local observation argument and change of variables follow the
corresponding lemmas for periodic shells in Volume. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.BoxStep
noncomputable section
open Flow Flow.FC Tiling Polymer Reblock Extraction Cluster Step Classical
set_option maxHeartbeats 1200000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {M : FluctuationLaw D} {X Y Z : Finset Blk} {x y : Blk} {ho : Odd L}
open FluctuationLaw Source
open Volume (mass)
def nextSource (t Δ : ℝ) (j : E3 → ℝ) (x : E3) := t^(3-Δ) * j (t • x)

variable {j : E3 → ℝ} {t : ℝ}

theorem nextSource_BC (ht : 0 < t) (Δ : ℝ) (hj : Ward1.BC j) :
    Ward1.BC (nextSource t Δ j) := by
  apply Ward1.BC.const_mul (w := fun x => j (t • x))
  obtain ⟨M,hM⟩ := hj.bd
  obtain ⟨R,hR⟩ := hj.supp
  refine ⟨hj.meas.comp (show Measurable (fun x : E3 => t • x) by fun_prop),⟨M,fun _ => hM _⟩,
    ⟨R/t,fun x hx => hR _ ?_⟩⟩
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_comm]
  exact (div_lt_iff₀ ht).mp hx

lemma scale_mass (ht : 0 < t) (Δ : ℝ) (j : E3 → ℝ) :
    mass (nextSource t Δ j) = t^(-Δ) * mass j := by
  simp only [mass,nextSource,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _)]
  rw [integral_const_mul,Measure.integral_comp_smul volume (fun x => |j x|) t,
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,
    Real.rpow_sub ht,Real.rpow_neg ht.le,Real.rpow_ofNat]
  field_simp

theorem smear_coarse (ht : 0 < t) (Δ : ℝ) (j : E3 → ℝ) (φ : Sm) :
    smearSource j (scl (t^(-Δ)) t⁻¹ φ) = smearSource (nextSource t Δ j) φ := by
  let f := fun x => j x * (φ : E3 → ℝ) (t⁻¹ • x)
  have he (x) : j x * (scl (t^(-Δ)) t⁻¹ φ : E3 → ℝ) x = t^(-Δ) * f x := by
    rw [scl_apply,mul_left_comm]
  have he' (x) : nextSource t Δ j x * (φ : E3 → ℝ) x = t^(3-Δ) * f (t • x) := by
    rw [nextSource,mul_assoc]; unfold f; rw [inv_smul_smul₀ ht.ne']
  unfold smearSource
  simp_rw [he,he']
  rw [integral_const_mul,integral_const_mul,Measure.integral_comp_smul volume f t,
    show Module.finrank ℝ E3 = 3 by simp,abs_of_pos (by positivity),smul_eq_mul,
    Real.rpow_sub ht,Real.rpow_neg ht.le,Real.rpow_ofNat]
  field_simp

theorem smear_local {S : Set E3} (hj : Ward1.BC j) (hS : ∀ x, j x ≠ 0 → x ∈ S) :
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
    exact (measurable_pi_apply (⟨x.val,hS _ x.property⟩ : S)).comp hm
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


def factorAt (μ : Measure Sm) (j : E3 → ℝ) (ζ : Sm) : ℂ :=
  factor μ (smearSource j) 1 ζ

theorem factor_local (μ : Measure Sm) (hj : Ward1.BC j) (h : ∀ p, j p ≠ 0 → p ∈ region L Z) :
    factorAt μ j ∈ ringAt L Z := by
  obtain ⟨f,hf,he⟩ := (smear_local hj h).exists_eq_measurable_comp
  refine ⟨fun x => (Real.exp (1 * f x - Var[smearSource j;μ] * 1^2 / 2) : ℂ),by fun_prop,?_⟩
  funext ζ
  unfold factorAt factor
  rw [congrFun he ζ]; rfl

def blend (L : ℕ) (Δ : ℝ) (φ ζ : Sm) := scl ((L:ℝ)^(-Δ)) (L:ℝ)⁻¹ φ + ζ

theorem smear_blend (hL : 1 ≤ L) (Δ : ℝ) (hj : Ward1.BC j) (φ ζ : Sm) :
    smearSource j (blend L Δ φ ζ) =
      smearSource (nextSource L Δ j) φ + smearSource j ζ := by
  have ht : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [← smear_coarse ht,blend]
  generalize scl _ _ φ = ψ
  unfold smearSource
  change (∫ x, j x * ((ψ : E3 → ℝ) x + (ζ : E3 → ℝ) x)) = _
  simp_rw [mul_add]
  exact integral_add (hj.mul_cont (sm_cont ψ)).integrable (hj.mul_cont (sm_cont ζ)).integrable

def tilted (μ : Measure Sm) (j : E3 → ℝ) (k : Pol) : Pol :=
  fun X ζ => factorAt μ j ζ * k X ζ

lemma tilted_at {k : Pol} (ha : Volume.At x k) (μ : Measure Sm) (j : E3 → ℝ) :
    Volume.At x (tilted μ j k) := by
  intro X hX
  funext ζ
  simp [tilted,ha _ hX]

def pairing (D : CovarianceData K₁ σ L e) (j : E3 → ℝ) :=
  ∫ p, j p * ∫ q, j q * (D.Γ : E3 → ℝ) (p-q)

namespace Slice
variable {K k : Pol} {s : Slice L}

lemma marked_tilt (s : Slice L) (μ : Measure Sm) (K k : Pol) (j : E3 → ℝ) (ζ : Sm) :
    s.marked K (tilted μ j k) ζ = factorAt μ j ζ * s.marked K k ζ := by
  simp only [marked,Ins.insertOne,Finset.sum_apply,Pi.mul_apply,tilted,mul_sum,mul_assoc]

include ho in
theorem source (hj : Ward1.BC j) (φ : Sm) (h : s.Admissible M.P K)
    (h' : s.Admissible M.P (K + tilted M.P j k)) (hk : Volume.At y k) :
    let Δ := scalingDimension e
    (∫ ζ, Complex.exp (smearSource j (blend L Δ φ ζ) : ℂ) * s.marked K k ζ ∂M.P) =
      Complex.exp ((pairing D j : ℂ)/2 + ∑ i ∈ s.box, s.E i) *
        Complex.exp (smearSource (nextSource L Δ j) φ : ℂ) *
        s.updated M.P K (tilted M.P j k) := by
  intro Δ
  let a := (pairing D j : ℂ)/2
  let c := (smearSource (nextSource L Δ j) φ : ℂ)
  have he (ζ) : Complex.exp (smearSource j (blend L Δ φ ζ) : ℂ) * s.marked K k ζ =
      (Complex.exp a * Complex.exp c) * s.marked K (tilted M.P j k) ζ := by
    have hv : Var[smearSource j;M.P] = pairing D j := M.source_variance hj
    rw [s.marked_tilt,factorAt,Source.factor,hv,one_mul,one_pow,mul_one,Complex.ofReal_exp,
      Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,smear_blend ho.pos Δ hj,
      Complex.ofReal_add,← mul_assoc,← Complex.exp_add,← Complex.exp_add]
    unfold c a
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul,one (ho := ho) h h' (tilted_at hk _ _),Complex.exp_add]
  unfold a c; ring

end Slice
end
end ConformalPhi4.BMS.BoxStep
