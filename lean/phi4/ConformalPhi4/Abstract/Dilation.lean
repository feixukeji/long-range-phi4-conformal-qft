import ConformalPhi4.Abstract.Endpoints
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
open MeasureTheory Filter Topology
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
namespace ConformalPhi4.Abstract
set_option maxHeartbeats 800000

open ProbabilityTheory Flow.FC
abbrev Test := 𝓢(R3, ℝ)

def dil (t : ℝ) : R3 ≃L[ℝ] R3 where
  toFun x := (Real.exp t)⁻¹ • x
  invFun x := Real.exp t • x
  map_add' := by intros; simp [smul_add]
  map_smul' := fun a x => smul_comm _ a x
  left_inv := fun x => smul_inv_smul₀ (Real.exp_pos t).ne' x
  right_inv := fun x => inv_smul_smul₀ (Real.exp_pos t).ne' x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def scale (Δ t : ℝ) : Test →L[ℝ] Test :=
  (Real.exp t)^(Δ-3) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dil t)

lemma scale_apply (Δ t : ℝ) (f : Test) (x : R3) :
    scale Δ t f x = (Real.exp t)^(Δ-3) * f ((Real.exp t)⁻¹ • x) := rfl

def lap (ν : Measure (Field R3)) (f : Test) := ∫ φ, Real.exp (φ f) ∂ν
def HasExp (ν : Measure (Field R3)) :=
  ∀ f : Test, HasCompactSupport f → Integrable (fun φ => Real.exp (φ f)) ν

variable {ν : Measure (Field R3)} [IsProbabilityMeasure ν] {Δ : ℝ}

theorem scale_of_laplace (he : HasExp ν)
    (h : ∀ f : Test, HasCompactSupport f → ∀ t, lap ν (scale Δ t f) = lap ν f) :
    DScale Δ ν := by
  intro r hr n f g hg
  let A := scale Δ (Real.log r)
  let U : Field R3 → Field R3 := fun φ => (φ : Test →L[ℝ] ℝ).comp A
  have hu : Measurable U :=
    (WeakDual.continuous_of_continuous_eval (g := U) fun x => FieldBorel.cont_ev (A x)).measurable
  have hinv : ν = ν.map U := by
    have : IsProbabilityMeasure (ν.map U) := Measure.isProbabilityMeasure_map hu.aemeasurable
    apply Determined.ext_charFun_cs
    intro x hx
    have hxt (a : ℝ) : HasCompactSupport (a • x : Test) :=
      HasCompactSupport.smul_left (f := fun _ => a) hx
    let X := fun φ : Field R3 => φ x
    let Y := fun φ : Field R3 => φ (A x)
    have eX : integrableExpSet X ν = Set.univ := by
      ext a
      simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
      simpa [X] using he _ (hxt a)
    have eq : mgf X ν = mgf Y ν := by
      funext a
      simpa [mgf,X,Y,lap,A] using (h _ (hxt a) (Real.log r)).symm
    have hchar := eqOn_complexMGF_of_mgf eq (show Complex.I ∈
      {z : ℂ | z.re ∈ interior (integrableExpSet X ν)} by simp [eX])
    rw [integral_map hu.aemeasurable (by
      have := (FieldBorel.cont_ev x).measurable
      exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp this).mul_const _)).aestronglyMeasurable)]
    simp only [complexMGF,mul_comm Complex.I] at hchar
    exact hchar
  have hA (i : Fin n) : g i = A (f i) := by
    ext x; unfold A; rw [scale_apply,Real.exp_log hr,hg]
  have H : (fun φ : Field R3 => fun i => φ (g i)) =
      (fun φ : Field R3 => fun i => φ (f i)) ∘ U := by
    funext φ i; rw [hA]; rfl
  rw [H,← Measure.map_map (measurable_pi_lambda _ fun i => (FieldBorel.cont_ev (f i)).measurable)
    hu,← hinv]

/-- The convergence input is restricted to the one-parameter dilation path.
F denotes finite-cutoff log Laplace transforms, W the mixed exponential
moments divided by their normalizations. -/
structure DilationMoments (ν : Measure (Field R3)) (Δ : ℝ) (f : Test)
    (W : ℝ → ℕ → ℕ → ℝ) where
  F : ℕ × ℕ → ℝ → ℝ
  limit : ℝ → ℝ
  derivative : ∀ N m t, HasDerivAt (F (N,m)) (W t N m) t
  moment : ∀ t, Tendsto (fun k => F k t) atTop (𝓝 (Real.log (lap ν (scale Δ t f))))
  mixed : TendstoLocallyUniformlyOn (fun k t => W t k.1 k.2) limit
    (atTop : Filter (ℕ × ℕ)) Set.univ

/-- A fixed-infrared estimate suffices for a joint limit. -/
theorem fixed_depth_zero {W J U I : ℕ → ℕ → ℝ} {w q : ℝ}
    (hw : Tendsto (Function.uncurry W) atTop (𝓝 w))
    (hid : ∀ N m, W N m = J N m + U N m + I N m)
    (hq : 0 ≤ q) (hq' : q < 1) (hJ : ∀ m, ∃ B : ℝ, ∀ N, |J N m| ≤ B*q^N)
    (hU : SmallEnd U) (hI : SmallEnd (Function.swap I)) : w = 0 := by
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hd : 0 < δ/4 := by positivity
  obtain ⟨⟨n₀,m₀⟩,ht⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw _ hd)
  obtain ⟨n₁,h₁⟩ := hU _ hd
  obtain ⟨m₁,h₂⟩ := hI _ hd
  let m := max m₀ m₁
  obtain ⟨B,hB⟩ := hJ m
  have Hb := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul B
  rw [mul_zero] at Hb
  obtain ⟨n₂,h₃⟩ := eventually_atTop.mp (Hb.eventually_le_const hd)
  let n := max n₀ (max n₁ n₂)
  have H : |W n m - w| < δ/4 := by
    rw [← Real.dist_eq]; exact ht (n,m) ⟨le_max_left _ _,le_max_left _ _⟩
  have H₁ := h₁ n (le_trans (le_max_left _ n₂) (le_max_right n₀ _)) m
  have H₂ : |I n m| ≤ δ/4 := h₂ m (le_max_right _ _) n
  have H₃ := (hB n).trans (h₃ n (le_trans (le_max_right n₁ _) (le_max_right n₀ _)))
  rw [hid] at H
  rw [abs_le]
  constructor <;> linarith [(abs_lt.mp H).1,(abs_lt.mp H).2,(abs_le.mp H₁).1,(abs_le.mp H₁).2,
    (abs_le.mp H₂).1,(abs_le.mp H₂).2,(abs_le.mp H₃).1,(abs_le.mp H₃).2]

theorem dilation_laplace (he : HasExp ν) {f : Test} (hf : HasCompactSupport f)
    {W : ℝ → ℕ → ℕ → ℝ} (u : DilationMoments ν Δ f W)
    (h : ∀ t, u.limit t = 0) (t : ℝ) : lap ν (scale Δ t f) = lap ν f := by
  let g := fun s => Real.log (lap ν (scale Δ s f))
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    rw [← h s]
    exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ u.mixed
      (Eventually.of_forall fun k x _ => u.derivative k.1 k.2 x)
      (fun x _ => u.moment x) (Set.mem_univ s)
  have eq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h0 : scale Δ 0 f = f := by ext; simp [scale_apply]
  unfold g at eq
  rw [h0] at eq
  have hs : HasCompactSupport (scale Δ t f) := by
    have H : HasCompactSupport (f ∘ dil t) := hf.comp_homeomorph (dil t).toHomeomorph
    exact HasCompactSupport.smul_left (f := fun _ => (Real.exp t)^(Δ-3)) H
  exact Real.log_injOn_pos (integral_exp_pos (he _ hs)) (integral_exp_pos (he _ hf)) eq
end ConformalPhi4.Abstract
