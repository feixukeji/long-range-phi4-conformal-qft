import ConformalQFT.TwistedVacuum
import ConformalQFT.MeshLocal

/-! Exact ratios for a finite cylinder of the signed spin law.
Integrability of both integrands is retained for subsequent Fubini
steps, including for unbounded real Laplace observables. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Classical Moving SpinCompact
open scoped SchwartzMap Real FourierTransform
open private linear_exp from ConformalQFT.SpinCompactExt
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option Elab.async false

variable {N H a : ℕ} {g m s : ℝ}

lemma signed_linear_int (hN : Odd N) (s : ℝ) (hg : 0 < g) (m : ℝ)
    {E : Finset Site} (a : E → ℝ) :
    Integrable (fun σ => Real.exp (linear a σ)) (signedLaw s g m hN) := by
  have := signed_probability hN s hg m
  exact (linear_exp a (signed_exp hN s hg m)).mono' (linear_continuous a).rexp.aestronglyMeasurable
    (ae_of_all _ fun σ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_abs_self _))

lemma sampled_line (ha : Odd a) (hH : Odd H) (Δ : ℝ) (f : Test)
    (hf : ∀ x, (a:ℝ)/4 ≤ ‖x‖ → f x = 0) (x : Vector (a*H)) :
    sampled Δ H f (extend (ha.mul hH) x.ofLp) = line H Δ f x := by
  let t := (H:ℝ)^(Δ-3)
  have he (z) : t * extend (ha.mul hH) x.ofLp z * f ((H:ℝ)⁻¹ • embed z) =
      f (point H z) * (t * extend (ha.mul hH) x.ofLp z) := mul_comm ..
  change (∑' z : Site, t * extend (ha.mul hH) x.ofLp z * f ((H:ℝ)⁻¹ • embed z)) = _
  simp_rw [he]
  rw [Prefix.sum_box hH.pos hf (fun z => t * extend (ha.mul hH) x.ofLp z)]
  rw [line,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extend_self,mul_comm, mul_assoc]

def mean (s g m : ℝ) (N : ℕ) := ∫ x, Real.exp (tilt s g m N x) ∂initialLaw s N

lemma mean_pos (s : ℝ) (hg : 0 < g) (m : ℝ) (N : ℕ) : 0 < mean s g m N :=
  integral_exp_pos (tilt_integrable s hg m N)

lemma read_signed (hN : Odd N) (s : ℝ) (hg : 0 < g) (m : ℝ)
    {P : Measure (Vector N)} (hP : P = ProbabilityTheory.multivariateGaussian 0 (operator N s)⁻¹)
    {J : Spin → ℝ} (hj : Measurable J) (hi : Integrable (fun σ => Real.exp (J σ)) (signedLaw s g m hN))
    {u : Vector N → ℝ} (hu : ∀ x, J (extend hN x.ofLp) = u x) :
    let G := fun x => Real.exp (u x) * weight s g m N x
    Measurable G ∧ Integrable G P ∧
    (∫ σ, Real.exp (J σ) ∂signedLaw s g m hN) = (∫ x, G x ∂P) / mean s g m N := by
  intro G
  let T := (MeasurableEquiv.toLp 2 (Coordinates N)).symm
  let j := J ∘ extend hN
  let v := tilt s g m N
  have hm : Measurable j := hj.comp (extend_continuous hN).measurable
  have hv : Measurable (v+j) := (tilt_continuous ..).measurable.add hm
  have he : G = (fun x => Real.exp ((v+j) x)) ∘ T := by
    funext x
    change Real.exp (u x) * Real.exp (v x.ofLp) = Real.exp (v x.ofLp + J (extend hN x.ofLp))
    rw [hu,Real.exp_add,mul_comm]
  have hp : initialLaw s N = P.map T := by rw [hP]; rfl
  have hI : Integrable (fun x => Real.exp ((v+j) x)) (initialLaw s N) := by
    rw [signedLaw,integrable_map_measure hj.exp.aestronglyMeasurable
      (extend_continuous hN).measurable.aemeasurable,twisted_density hN,
      integrable_tilted_iff (tilt_integrable s hg m N)] at hi
    simp only [Pi.add_apply,Real.exp_add]
    exact hi
  rw [he]
  refine ⟨hv.exp.comp T.measurable,?_,?_⟩
  · rw [hp] at hI
    exact hI.comp_measurable T.measurable
  rw [signedLaw,integral_map (extend_continuous hN).measurable.aemeasurable
    hj.exp.aestronglyMeasurable,twisted_density hN,integral_exp_tilted _ (fun x => J (extend hN x))]
  refine congrArg (· / mean s g m N) ?_
  rw [hp]
  exact integral_map T.measurable.aemeasurable hv.exp.aestronglyMeasurable

lemma read_weight (s g m : ℝ) {P : Measure (Vector N)}
    (hP : P = ProbabilityTheory.multivariateGaussian 0 (operator N s)⁻¹) :
    (∫ x, weight s g m N x ∂P) = mean s g m N := by
  rw [mean,initialLaw,← hP,integral_map (MeasurableEquiv.measurable _).aemeasurable
    (tilt_continuous ..).rexp.aestronglyMeasurable]
  rfl

lemma cancel_scalar {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    {Z : Ω → ℂ} {b : ℂ} (hb : b ≠ 0) (hi : Integrable f P)
    (he : ∀ᵐ φ ∂P, (f φ : ℂ) = b * Z φ) :
    Integrable Z P ∧ (↑(∫ φ, f φ ∂P) : ℂ) = b * ∫ φ, Z φ ∂P := by
  have hx : Integrable (fun φ => b * Z φ) P := hi.ofReal.congr he
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hb) _).mp hx,?_⟩
  rw [← integral_complex_ofReal,← integral_const_mul]
  exact integral_congr_ae he

variable {S : System}

theorem ratio (hN : Odd N) (k : ℕ) (P : Measure Sm) [IsProbabilityMeasure P]
    (hp : assemble S.F (power S.ε) S.L N k (P.map (sample N S.L k S.ε)) =
      ProbabilityTheory.multivariateGaussian 0 (operator N (power S.ε))⁻¹)
    (hg : 0 < g) (m : ℝ) {J : Spin → ℝ} (hj : Measurable J)
    (hi : Integrable (fun σ => Real.exp (J σ)) (signedLaw (power S.ε) g m hN))
    {u : Vector N → ℝ} (hu : ∀ x, J (extend hN x.ofLp) = u x)
    {Z W : Sm → ℂ} {b c : ℂ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : ∀ᵐ φ ∂P, (early S g m N k φ : ℂ) = b * Z φ)
    (hw : ∀ᵐ φ ∂P, (↑(∫ x, Real.exp (u x) * weight (power S.ε) g m N x ∂prefixLaw S N k φ) : ℂ) =
      c * b * W φ) :
    Integrable Z P ∧ Integrable W P ∧ (∫ φ, Z φ ∂P) ≠ 0 ∧
      (↑(∫ σ, Real.exp (J σ) ∂signedLaw (power S.ε) g m hN) : ℂ) =
        c * ((∫ φ, W φ ∂P) / ∫ φ, Z φ ∂P) := by
  have := Measure.isProbabilityMeasure_map (μ := P) (sample_meas N S.L k S.ε).aemeasurable
  have := assemble_prob S.F (power S.ε) S.L N k (P.map (sample N S.L k S.ε))
  obtain ⟨hm,hi',hv⟩ := read_signed hN _ hg m hp hj hi hu
  obtain ⟨h₁,e₁⟩ := disintegrate S P (sample_meas N S.L k S.ε) k (weight_meas ..)
    (weight_int (power S.ε) hg m _)
  obtain ⟨h₂,e₂⟩ := disintegrate S P (sample_meas N S.L k S.ε) k hm hi'
  obtain ⟨hz',ez⟩ := cancel_scalar hb h₁ hz
  obtain ⟨hw',ew⟩ := cancel_scalar (mul_ne_zero hc hb) h₂ hw
  rw [read_weight _ _ _ hp] at e₁
  rw [← e₁] at ez
  have hn : (∫ φ, Z φ ∂P) ≠ 0 := right_ne_zero_of_mul
    (ez.symm.trans_ne (Complex.ofReal_ne_zero.mpr (mean_pos (power S.ε) hg m N).ne'))
  refine ⟨hz',hw',hn,?_⟩
  rw [hv,e₂,Complex.ofReal_div,ew,ez,mul_assoc,mul_div_assoc,
    mul_div_mul_left _ _ hb]

end
end ConformalQFT.Lattice.Mesh.Quotient
