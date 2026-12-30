/-
有紫外、红外截断时的 Ward 恒等式（命题 12.1 的核心）：
对高斯场 `φ`（协方差 `C₀(x-y)`）、密度 `e^{-V}`、`V = ∫ χ {g :φ⁴:_c + μ :φ²:_c}` 与紧支向量场 `ξ`，
对 `e^{φ(j)-V}` 作高斯分部积分，再对空间作分部积分。
-/
import ConformalPhi4.UMom

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ward1

open Flow.FC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- 光滑、平稳的中心高斯场，协方差 `E[φ(x)φ(y)] = C₀(x - y)`。 -/
structure GF (P : Measure Ω) (φ : Ω → Sm) (C₀ : Sm) : Prop where
  meas : Measurable φ
  gauss : IsGaussianProcess (fun (t : Option (Fin 3) × E3) ω =>
    t.1.elim ((φ ω : E3 → ℝ) t.2) fun ν => (pd ν (φ ω) : E3 → ℝ) t.2) P
  mean0 : ∀ y, ∫ ω, (φ ω : E3 → ℝ) y ∂P = 0
  mean1 : ∀ ν y, ∫ ω, (pd ν (φ ω) : E3 → ℝ) y ∂P = 0
  cov00 : ∀ x y, ∫ ω, (φ ω : E3 → ℝ) x * (φ ω : E3 → ℝ) y ∂P = (C₀ : E3 → ℝ) (x - y)
  cov10 : ∀ ν x y, ∫ ω, (pd ν (φ ω) : E3 → ℝ) x * (φ ω : E3 → ℝ) y ∂P = (pd ν C₀ : E3 → ℝ) (x - y)
  var1 : ∃ c : ℝ, ∀ ν y, ∫ ω, (pd ν (φ ω) : E3 → ℝ) y ^ 2 ∂P ≤ c

namespace GF

variable {φ : Ω → Sm} {C₀ : Sm} (h : GF P φ C₀)

include h

lemma um : UM P fun ω y => (φ ω : E3 → ℝ) y := by
  refine UM.gauss (joint_meas.comp ((h.meas.comp measurable_fst).prodMk measurable_snd))
    (fun y => h.gauss.hasGaussianLaw_eval (none, y)) h.mean0 (c := (C₀ : E3 → ℝ) 0) fun y => ?_
  have := h.cov00 y y
  rw [sub_self] at this
  rw [← this]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω => by simp only; ring))

lemma umexp (a : ℝ) : UM P fun ω y => Real.exp (a * (φ ω : E3 → ℝ) y) := by
  refine UM.exp_gauss (X := fun ω y => (φ ω : E3 → ℝ) y) (joint_meas.comp ((h.meas.comp measurable_fst).prodMk measurable_snd))
    (fun y => h.gauss.hasGaussianLaw_eval (none, y)) h.mean0 (c := (C₀ : E3 → ℝ) 0) (fun y => ?_) a
  have := h.cov00 y y
  rw [sub_self] at this
  rw [← this]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun ω => by simp only; ring))

lemma umd (ν : Fin 3) : UM P fun ω y => (pd ν (φ ω) : E3 → ℝ) y := by
  obtain ⟨c, hc⟩ := h.var1
  exact UM.gauss (joint_meas.comp ((((pd_meas ν).comp h.meas).comp measurable_fst).prodMk measurable_snd))
    (fun y => h.gauss.hasGaussianLaw_eval (some ν, y)) (h.mean1 ν) (hc ν)

lemma even (x : E3) : (C₀ : E3 → ℝ) (-x) = (C₀ : E3 → ℝ) x := by
  have h1 := h.cov00 x 0
  have h2 := h.cov00 0 x
  rw [sub_zero] at h1
  rw [zero_sub] at h2
  rw [← h1, ← h2]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

lemma d0 (ν : Fin 3) : (pd ν C₀ : E3 → ℝ) 0 = 0 := by
  have h1 : HasFDerivAt (C₀ : E3 → ℝ) (fderiv ℝ (C₀ : E3 → ℝ) 0) 0 := (sm_diff C₀ 0).hasFDerivAt
  have h2 : HasFDerivAt (fun x => (C₀ : E3 → ℝ) (-x)) ((fderiv ℝ (C₀ : E3 → ℝ) 0).comp (-ContinuousLinearMap.id ℝ E3)) 0 := by
    have h3 : HasFDerivAt (fun x : E3 => -x) (-ContinuousLinearMap.id ℝ E3) 0 := (hasFDerivAt_id 0).neg
    have h4 : HasFDerivAt (C₀ : E3 → ℝ) (fderiv ℝ (C₀ : E3 → ℝ) 0) (-(0 : E3)) := by rwa [neg_zero]
    exact h4.comp 0 h3
  have h5 : (fun x => (C₀ : E3 → ℝ) (-x)) = (C₀ : E3 → ℝ) := funext h.even
  rw [h5] at h2
  have h6 := congrArg (fun A => A (Pi.single ν (1 : ℝ))) (h1.unique h2)
  rw [pd_apply]
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, ContinuousLinearMap.id_apply, map_neg] at h6
  linarith

end GF

/-! ### 位势 -/

/-- `g :t⁴:_c + μ :t²:_c` 与它的导数。 -/
def v0 (g μ c t : ℝ) : ℝ := g * (t ^ 4 - 6 * c * t ^ 2 + 3 * c ^ 2) + μ * (t ^ 2 - c)
def v1 (g μ c t : ℝ) : ℝ := g * (4 * t ^ 3 - 12 * c * t) + 2 * μ * t
def v2 (g μ c t : ℝ) : ℝ := g * (12 * t ^ 2 - 12 * c) + 2 * μ

lemma v0_taylor (g μ c t s : ℝ) : v0 g μ c (t + s) = v0 g μ c t + s * v1 g μ c t + s ^ 2 * (v2 g μ c t / 2) +
    s ^ 3 * (4 * g * t) + s ^ 4 * g := by simp only [v0, v1, v2]; ring

lemma v0_deriv (g μ c t : ℝ) : HasDerivAt (v0 g μ c) (v1 g μ c t) t := by
  have h1 := (((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 2 t).const_mul (6 * c))).add_const (3 * c ^ 2)).const_mul g
  have h2 := ((hasDerivAt_pow 2 t).sub_const c).const_mul μ
  refine (h1.add h2).congr_deriv ?_
  simp only [v1]; push_cast; ring

lemma v1_deriv (g μ c t : ℝ) : HasDerivAt (v1 g μ c) (v2 g μ c t) t := by
  have h1 := (((hasDerivAt_pow 3 t).const_mul 4).sub ((hasDerivAt_id t).const_mul (12 * c))).const_mul g
  have h2 := (hasDerivAt_id t).const_mul (2 * μ)
  refine (h1.add h2).congr_deriv ?_
  simp only [v2]; push_cast; ring

lemma v0_cont (g μ c : ℝ) : Continuous (v0 g μ c) := by unfold v0; fun_prop
lemma v1_cont (g μ c : ℝ) : Continuous (v1 g μ c) := by unfold v1; fun_prop
lemma v2_cont (g μ c : ℝ) : Continuous (v2 g μ c) := by unfold v2; fun_prop

lemma v0_below {g : ℝ} (hg : 0 < g) (μ c : ℝ) : ∃ A, ∀ t, -A ≤ v0 g μ c t := by
  refine ⟨(6 * c * g - μ) ^ 2 / (4 * g) + |3 * g * c ^ 2| + |μ * c|, fun t => ?_⟩
  have h1 : v0 g μ c t = g * (t ^ 2 - (6 * c * g - μ) / (2 * g)) ^ 2 - (6 * c * g - μ) ^ 2 / (4 * g) + 3 * g * c ^ 2 - μ * c := by
    simp only [v0]; field_simp; ring
  rw [h1]
  have h2 : 0 ≤ g * (t ^ 2 - (6 * c * g - μ) / (2 * g)) ^ 2 := by positivity
  linarith [neg_abs_le (3 * g * c ^ 2), le_abs_self (μ * c)]

/-- `φ(j)`、`V(φ)`、`V'(φ; k)`、`e^{φ(j) - V(φ)}`。 -/
noncomputable def Jf (j : E3 → ℝ) (ψ : Sm) : ℝ := ∫ y, j y * (ψ : E3 → ℝ) y
noncomputable def Vf (χ : E3 → ℝ) (g μ c : ℝ) (ψ : Sm) : ℝ := ∫ y, χ y * v0 g μ c ((ψ : E3 → ℝ) y)
noncomputable def V1 (χ : E3 → ℝ) (g μ c : ℝ) (ψ k : Sm) : ℝ := ∫ y, χ y * (v1 g μ c ((ψ : E3 → ℝ) y) * (k : E3 → ℝ) y)
noncomputable def Gf (j χ : E3 → ℝ) (g μ c : ℝ) (ψ : Sm) : ℝ := Real.exp (Jf j ψ - Vf χ g μ c ψ)

variable {j χ : E3 → ℝ} {g μ c : ℝ}

lemma int_meas {w : E3 → ℝ} (hw : BC w) {f : Sm → E3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun ψ : Sm => ∫ y, w y * f ψ y := by
  have h1 : Measurable fun q : Sm × E3 => w q.2 * f q.1 q.2 := (hw.meas.comp measurable_snd).mul hf
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma Jf_meas (hj : BC j) : Measurable (Jf j) := int_meas hj joint_meas

lemma Vf_meas (hχ : BC χ) : Measurable (Vf χ g μ c) :=
  int_meas hχ ((v0_cont g μ c).measurable.comp joint_meas)

lemma V1_meas (hχ : BC χ) (k : Sm) : Measurable fun ψ => V1 χ g μ c ψ k :=
  int_meas hχ (((v1_cont g μ c).measurable.comp joint_meas).mul ((sm_cont k).measurable.comp measurable_snd))

lemma Gf_meas (hj : BC j) (hχ : BC χ) : Measurable (Gf j χ g μ c) :=
  Real.measurable_exp.comp ((Jf_meas hj).sub (Vf_meas hχ))

lemma int_bc {w f : E3 → ℝ} (hw : BC w) (hf : Continuous f) : Integrable (fun y => w y * f y) volume :=
  (hw.mul_cont hf).integrable

lemma Jf_line (hj : BC j) (ψ k : Sm) (s : ℝ) : Jf j (ψ + s • k) = Jf j ψ + s * Jf j k := by
  rw [Jf, Jf, Jf, ← integral_const_mul, ← integral_add (int_bc hj (sm_cont ψ)) ((int_bc hj (sm_cont k)).const_mul s)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change j y * ((ψ : E3 → ℝ) y + s * (k : E3 → ℝ) y) = _
  ring

lemma Vf_line (hχ : BC χ) (ψ k : Sm) (s : ℝ) : Vf χ g μ c (ψ + s • k) = Vf χ g μ c ψ + s * V1 χ g μ c ψ k +
    s ^ 2 * (∫ y, χ y * (v2 g μ c ((ψ : E3 → ℝ) y) / 2 * (k : E3 → ℝ) y ^ 2)) +
    s ^ 3 * (∫ y, χ y * (4 * g * (ψ : E3 → ℝ) y * (k : E3 → ℝ) y ^ 3)) + s ^ 4 * ∫ y, χ y * (g * (k : E3 → ℝ) y ^ 4) := by
  have c1 := (v0_cont g μ c).comp (sm_cont ψ)
  have c2 := (v1_cont g μ c).comp (sm_cont ψ)
  have c3 := (v2_cont g μ c).comp (sm_cont ψ)
  have ck := sm_cont k
  have i0 := int_bc hχ c1
  have i1 := (int_bc hχ (c2.mul ck)).const_mul s
  have i2 := (int_bc hχ ((c3.div_const 2).mul (ck.pow 2))).const_mul (s ^ 2)
  have i3 := (int_bc hχ ((continuous_const.mul (sm_cont ψ)).mul (ck.pow 3)) (f := fun y => 4 * g * (ψ : E3 → ℝ) y * (k : E3 → ℝ) y ^ 3)).const_mul (s ^ 3)
  have i4 := (int_bc hχ (continuous_const.mul (ck.pow 4)) (f := fun y => g * (k : E3 → ℝ) y ^ 4)).const_mul (s ^ 4)
  rw [Vf, Vf, V1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have e := integral_add (((i0.add i1).add i2).add i3) i4
  rw [integral_add' ((i0.add i1).add i2) i3, integral_add' (i0.add i1) i2, integral_add' i0 i1] at e
  refine Eq.trans ?_ e
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change χ y * v0 g μ c ((ψ : E3 → ℝ) y + s * (k : E3 → ℝ) y) = _
  rw [v0_taylor]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp]; ring

/-- `s ↦ e^{φ(j)-V}` 沿 `k` 的导数。 -/
lemma Gf_deriv (hj : BC j) (hχ : BC χ) (ψ k : Sm) :
    HasDerivAt (fun s : ℝ => Gf j χ g μ c (ψ + s • k)) (Gf j χ g μ c ψ * (Jf j k - V1 χ g μ c ψ k)) 0 := by
  have e : (fun s : ℝ => Gf j χ g μ c (ψ + s • k)) = fun s : ℝ => Real.exp (Jf j ψ + s * Jf j k - (Vf χ g μ c ψ + s * V1 χ g μ c ψ k +
      s ^ 2 * (∫ y, χ y * (v2 g μ c ((ψ : E3 → ℝ) y) / 2 * (k : E3 → ℝ) y ^ 2)) +
      s ^ 3 * (∫ y, χ y * (4 * g * (ψ : E3 → ℝ) y * (k : E3 → ℝ) y ^ 3)) + s ^ 4 * ∫ y, χ y * (g * (k : E3 → ℝ) y ^ 4))) := by
    funext s; rw [Gf, Jf_line hj, Vf_line hχ]
  rw [e]
  set A := V1 χ g μ c ψ k
  generalize (∫ y, χ y * (v2 g μ c ((ψ : E3 → ℝ) y) / 2 * (k : E3 → ℝ) y ^ 2)) = B
  generalize (∫ y, χ y * (4 * g * (ψ : E3 → ℝ) y * (k : E3 → ℝ) y ^ 3)) = C
  generalize (∫ y, χ y * (g * (k : E3 → ℝ) y ^ 4)) = D
  have h1 : HasDerivAt (fun s : ℝ => Jf j ψ + s * Jf j k - (Vf χ g μ c ψ + s * A + s ^ 2 * B + s ^ 3 * C + s ^ 4 * D))
      (Jf j k - A) 0 := by
    have a1 := ((hasDerivAt_id (0 : ℝ)).mul_const (Jf j k)).const_add (Jf j ψ)
    have a2 := ((((hasDerivAt_id (0 : ℝ)).mul_const A).const_add (Vf χ g μ c ψ)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const B)).add ((hasDerivAt_pow 3 (0 : ℝ)).mul_const C) |>.add
      ((hasDerivAt_pow 4 (0 : ℝ)).mul_const D)
    refine (a1.sub a2).congr_deriv ?_
    simp
  refine (h1.exp).congr_deriv ?_
  simp [Gf]

/-! ### 矩 -/

section

variable {φ : Ω → Sm} {C₀ : Sm} (h : GF P φ C₀)

include h

lemma um_v1 : UM P fun ω y => v1 g μ c ((φ ω : E3 → ℝ) y) := by
  refine ((((h.um.pow 3).const_mul (4 * g)).sub (h.um.const_mul (12 * c * g))).add (h.um.const_mul (2 * μ))).congr fun ω y => ?_
  simp only [v1]; ring

lemma um_v2 : UM P fun ω y => v2 g μ c ((φ ω : E3 → ℝ) y) := by
  refine (((h.um.pow 2).const_mul (12 * g)).add (UM.const (2 * μ - 12 * c * g))).congr fun ω y => ?_
  simp only [v2]; ring

lemma um_v0 : UM P fun ω y => v0 g μ c ((φ ω : E3 → ℝ) y) := by
  refine (((h.um.pow 4).const_mul g).add (((h.um.pow 2).const_mul (μ - 6 * c * g)).add
    (UM.const (3 * c ^ 2 * g - μ * c)))).congr fun ω y => ?_
  simp only [v0]; ring

/-- `e^{φ(j)}` 的一切矩有限。 -/
lemma um_expJ (hj : BC j) : UM P fun ω _ => Real.exp (Jf j (φ ω)) := by
  obtain ⟨M, hM⟩ := hj.bd
  obtain ⟨R, hR⟩ := hj.supp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B : Set E3 := Metric.closedBall 0 (max R 1) with hB
  have hBfin : volume B < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hBpos : 0 < volume B := Metric.measure_closedBall_pos _ _ (by positivity)
  set m : ℝ := (volume B).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hJm : Measurable fun q : Ω × E3 => Real.exp (Jf j (φ q.1)) :=
    Real.measurable_exp.comp (((Jf_meas hj).comp h.meas).comp measurable_fst)
  refine ⟨hJm, fun p => ?_⟩
  set a : ℝ := p * m * M with ha
  have ha0 : 0 ≤ a := by positivity
  have hum := (h.umexp a).add (h.umexp (-a))
  have hw : BC (B.indicator fun _ => m⁻¹) := by
    refine ⟨measurable_const.indicator hBm, ⟨m⁻¹, fun y => ?_⟩, ⟨max R 1, fun y hy => ?_⟩⟩
    · by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, abs_of_pos (inv_pos.2 hm0)]
      · rw [indicator_of_notMem hy, abs_zero]; positivity
    · refine indicator_of_notMem (fun h' => ?_) _
      rw [hB, Metric.mem_closedBall, dist_zero_right] at h'
      exact absurd hy (not_lt.2 h')
  -- Jensen
  have key : ∀ ω, Real.exp (p * Jf j (φ ω)) ≤ ∫ y, B.indicator (fun _ => m⁻¹) y *
      (Real.exp (a * (φ ω : E3 → ℝ) y) + Real.exp (-a * (φ ω : E3 → ℝ) y)) := by
    intro ω
    set A : ℝ := p * Jf j (φ ω) with hA
    have hc := sm_cont (φ ω)
    have i1 : Integrable fun y => p * (j y * (φ ω : E3 → ℝ) y) := (int_bc hj hc).const_mul _
    have i2 : Integrable (B.indicator fun _ => m⁻¹) := hw.integrable
    have hvol : ∫ y, B.indicator (fun _ => m⁻¹) y = 1 := by
      rw [integral_indicator hBm, setIntegral_const, smul_eq_mul]
      exact mul_inv_cancel₀ hm0.ne'
    have i3 : Integrable fun y => Real.exp A * (B.indicator (fun _ => m⁻¹) y * (1 - A) + p * (j y * (φ ω : E3 → ℝ) y)) :=
      ((i2.mul_const _).add i1).const_mul _
    have e1 : Real.exp A = ∫ y, Real.exp A * (B.indicator (fun _ => m⁻¹) y * (1 - A) + p * (j y * (φ ω : E3 → ℝ) y)) := by
      rw [integral_const_mul, integral_add (i2.mul_const _) i1, integral_mul_const, hvol, integral_const_mul]
      change _ = Real.exp A * (1 * (1 - A) + A)
      ring
    rw [e1]
    refine integral_mono i3 (int_bc hw (by fun_prop)) fun y => ?_
    by_cases hy : y ∈ B
    · simp only [indicator_of_mem hy]
      set t := (φ ω : E3 → ℝ) y
      have h1 := Real.add_one_le_exp (p * m * (j y * t) - A)
      have h2 : Real.exp (p * m * (j y * t)) ≤ Real.exp (a * t) + Real.exp (-a * t) := by
        have h3 : p * m * (j y * t) ≤ a * |t| := by
          have h4 : j y * t ≤ M * |t| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _))
          have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (p : ℝ) * m)
          linarith
        rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩
        · rw [e] at h3; linarith [Real.exp_le_exp.2 h3, Real.exp_pos (-a * t)]
        · rw [e] at h3
          have : a * -t = -a * t := by ring
          rw [this] at h3
          linarith [Real.exp_le_exp.2 h3, Real.exp_pos (a * t)]
      have h5 : Real.exp A * (p * m * (j y * t) - A + 1) ≤ Real.exp (p * m * (j y * t)) := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos A).le
        rwa [← Real.exp_add, add_sub_cancel] at this
      have h6 : Real.exp A * (m⁻¹ * (1 - A) + p * (j y * t)) = m⁻¹ * (Real.exp A * (p * m * (j y * t) - A + 1)) := by
        field_simp; ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left (h5.trans h2) (inv_pos.2 hm0).le
    · have : j y = 0 := hR y (by
        rw [hB, Metric.mem_closedBall, dist_zero_right, not_le] at hy
        exact (le_max_left _ _).trans_lt hy)
      simp only [indicator_of_notMem hy, this]; simp
  set I : ℝ := ∫ ω, (∫ y, B.indicator (fun _ => m⁻¹) y * (Real.exp (a * (φ ω : E3 → ℝ) y) + Real.exp (-a * (φ ω : E3 → ℝ) y))) ∂P
  refine ⟨I.toNNReal, fun _ => ?_⟩
  have hI := hum.int_int hw
  calc ∫⁻ ω, ‖Real.exp (Jf j (φ ω))‖ₑ ^ p ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (p * Jf j (φ ω))) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (∫ y, B.indicator (fun _ => m⁻¹) y *
          (Real.exp (a * (φ ω : E3 → ℝ) y) + Real.exp (-a * (φ ω : E3 → ℝ) y))) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (key ω)
    _ = ENNReal.ofReal I := (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun ω => (Real.exp_pos _).le.trans (key ω))).symm
    _ = _ := rfl

/-- `e^{φ(j) - V(φ)}` 的一切矩有限。 -/
lemma um_G (hj : BC j) (hχ : BC χ) (hχ0 : ∀ y, 0 ≤ χ y) (hg : 0 < g) : UM P fun ω _ => Gf j χ g μ c (φ ω) := by
  obtain ⟨A, hA⟩ := v0_below hg μ c
  refine (um_expJ h hj).of_le (((Gf_meas hj hχ).comp h.meas).comp measurable_fst) (c := Real.exp (∫ y, χ y * A)) fun ω _ => ?_
  rw [Gf, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : ∫ y, χ y * (-A) ≤ Vf χ g μ c (φ ω) :=
    integral_mono (int_bc hχ continuous_const) (int_bc hχ ((v0_cont g μ c).comp (sm_cont _))) fun y =>
      mul_le_mul_of_nonneg_left (hA _) (hχ0 y)
  have h2 : ∫ y, χ y * (-A) = -∫ y, χ y * A := by rw [← integral_neg]; congr 1; funext y; ring
  linarith

end

end Ward1

end ConformalPhi4
