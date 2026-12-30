import ConformalQFT.ContinuousField

/-! A local interaction on a fundamental cube. The value on the plane
does not affect the volume integral. Both halves use the same Wick variance. -/
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate ComplexOrder
namespace ConformalQFT
open ConformalPhi4
noncomputable section
set_option maxHeartbeats 1300000

lemma tilted_form {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (θ : Ω → Ω)
    (V : Ω → ℝ) (F : Ω → ℂ) :
    let w := fun ω => Real.exp (-V ω)
    let U := fun ω => -V (θ ω) + -V ω
    let G := fun ω => (w ω : ℂ) * F ω
    (∫ ω, conj (F (θ ω)) * F ω ∂μ.tilted U) =
      ((∫ ω, Real.exp (U ω) ∂μ)⁻¹ : ℝ) • (∫ ω, conj (G (θ ω)) * G ω ∂μ) := by
  intro w U G
  rw [integral_tilted, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [U,G,w,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_inv,
    map_mul,Complex.conj_ofReal,Real.exp_add,Complex.ofReal_mul]
  ring

lemma tilted_pos {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (θ : Ω → Ω)
    (V : Ω → ℝ) (F : Ω → ℂ)
    (h : let G := fun ω => (Real.exp (-V ω) : ℂ) * F ω
         0 ≤ ∫ ω, conj (G (θ ω)) * G ω ∂μ) :
    0 ≤ ∫ ω, conj (F (θ ω)) * F ω ∂μ.tilted (fun ω => -V (θ ω) + -V ω) := by
  rw [tilted_form]
  exact smul_nonneg (inv_nonneg.mpr (integral_nonneg fun _ => (Real.exp_pos _).le)) h

namespace Sample

def onsite (v g m t : ℝ) := g * wick4 v t + m * wick2 v t

def floorCost (v g m : ℝ) := (m-6*v*g)^2/(4*g) - 3*g*v^2 + m*v

lemma onsite_lower {g : ℝ} (hg : 0 < g) (v m t : ℝ) :
    -floorCost v g m ≤ onsite v g m t := by
  rw [← sub_nonneg]
  have he : onsite v g m t - -floorCost v g m = (2*g*t^2 + m-6*v*g)^2/(4*g) := by
    unfold onsite floorCost wick4 wick2
    field_simp
    ring
  rw [he]
  positivity

def halfBox (T : ℝ) : Set R3 :=
  {x | x 0 ∈ Icc 0 (T/2) ∧ x 1 ∈ Icc (-T/2) (T/2) ∧ x 2 ∈ Icc (-T/2) (T/2)}

lemma compact_halfBox (T : ℝ) : IsCompact (halfBox T) := by
  let a : Fin 3 → ℝ := ![0,-T/2,-T/2]
  let b : Fin 3 → ℝ := fun _ => T/2
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have he : halfBox T = e ⁻¹' Icc a b := by
    ext x
    change (_ ∧ _ ∧ _) ↔ (∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ b i)
    constructor
    · rintro ⟨⟨h0,k0⟩,⟨h1,k1⟩,h2,k2⟩
      constructor <;> intro i <;> fin_cases i <;> assumption
    · rintro ⟨h,k⟩
      exact ⟨⟨h 0,k 0⟩,⟨h 1,k 1⟩,h 2,k 2⟩
  rw [he]
  rw [← Homeomorph.image_symm]
  exact isCompact_Icc.image e.symm.continuous

def halfAction (T v g m : ℝ) (ω : Sample) :=
  ∫ x in halfBox T, onsite v g m (ω x)

def logWeight (T v g m : ℝ) (ω : Sample) :=
  -halfAction T v g m (bounce Plane.time ω) + -halfAction T v g m ω

def tilted (μ : Measure Sample) (T v g m : ℝ) := μ.tilted (logWeight T v g m)

lemma action_meas (T v g m : ℝ) : Measurable[onSet (halfBox T)] (halfAction T v g m) :=
  integral_local (compact_halfBox T).measurableSet (fun _ => onsite v g m)
    (by unfold Function.uncurry onsite wick2 wick4; fun_prop)

lemma half_bound (T v g m : ℝ) (hg : 0 < g) (ω : Sample) :
    -halfAction T v g m ω ≤ (volume.real (halfBox T)) * floorCost v g m := by
  have h := compact_halfBox T
  have hi : Continuous (fun x => onsite v g m (ω x)) := by
    unfold onsite wick4 wick2
    fun_prop
  have he := integral_mono (integrableOn_const (μ := volume) (C := -floorCost v g m) h.measure_lt_top.ne)
    (hi.continuousOn.integrableOn_compact h) (fun x => onsite_lower hg v m (ω x))
  rw [setIntegral_const,smul_eq_mul,mul_neg] at he
  unfold halfAction
  linarith

theorem tilted_prob (μ : Measure Sample) [IsProbabilityMeasure μ]
    (T v g m : ℝ) (hg : 0 < g) : IsProbabilityMeasure (tilted μ T v g m) := by
  have hm : Measurable (halfAction T v g m) := (action_meas ..).mono (onSet_le _) le_rfl
  have hp : Measurable (logWeight T v g m) :=
    (hm.comp (continuous_bounce Plane.time).measurable).neg.add hm.neg
  apply isProbabilityMeasure_tilted
  refine Integrable.of_bound hp.exp.aestronglyMeasurable
    (Real.exp (2 * (volume.real (halfBox T) * floorCost v g m))) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,two_mul]
  exact add_le_add (half_bound _ _ _ _ hg _) (half_bound _ _ _ _ hg _)

variable {μ : Measure Sample} [IsProbabilityMeasure μ] {K : R3 → R3 → ℝ}

theorem onsite_positive {T v g m : ℝ} (hg : 0 < g)
    (gauss : GaussianCoordinates μ obs K) (hs : ∀ x y, K x y = K y x)
    (hr : ∀ x y, K (Plane.time.θ x) (Plane.time.θ y) = K x y)
    (hp : ∀ (k : ℕ) (x : Fin k → halfBox T),
      (Matrix.of fun i j => (K (Plane.time.θ (x i).val) (x j).val : ℂ)).PosSemidef)
    {F : Sample → ℂ} (hf : Measurable[onSet (halfBox T)] F)
    {B : ℝ} (hb : ∀ ω, ‖F ω‖ ≤ B) :
    0 ≤ ∫ ω, conj (F (bounce Plane.time ω)) * F ω ∂tilted μ T v g m := by
  refine tilted_pos μ (bounce Plane.time) (halfAction T v g m) F ?_
  intro G
  have hm : Measurable[onSet (halfBox T)] G :=
    (Complex.continuous_ofReal.measurable.comp (action_meas T v g m).neg.exp).mul hf
  refine gauss.positive measurable_obs hs Plane.time.θ hr (bounce Plane.time)
    (invariant gauss _ hr) (fun _ _ => rfl) (halfBox T) hp ?_ hm
  refine MemLp.of_bound (hm.mono (onSet_le _) le_rfl).aestronglyMeasurable
    (Real.exp (volume.real (halfBox T) * floorCost v g m) * B) (ae_of_all _ fun ω => ?_)
  unfold G
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr (half_bound T v g m hg ω)) (hb ω)
    (norm_nonneg _) (Real.exp_pos _).le

end Sample
end
end ConformalQFT
