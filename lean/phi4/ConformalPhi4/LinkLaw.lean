/-
分数高斯场磨光、伸缩后，在有限区域内与主模型的场同分布。
-/
import ConformalPhi4.ModelCov
import ConformalPhi4.CutMeas
import ConformalPhi4.PremiseWick

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss Smear CutMeas

/-! ### 二次型的伸缩 -/

lemma covForm_smul (Δ c : ℝ) (h : 𝓢(R3, ℝ)) : covForm Δ (c • h) = c ^ 2 * covForm Δ h := by
  rw [← covF, ← covF, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  beta_reduce
  have : FT R3 (c • h) k = c • FT R3 h k := by rw [map_smul]; rfl
  rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

/-! ### 模型与磨光函数的对应 -/

/-- 模型的 `ρ` 是磨光函数的伸缩。 -/
def RhoOf (D : CD) (ρ : Mollifier R3) (ℓ : ℝ) : Prop := ∀ y : R3, (D.ρ : E3 → ℝ) (WithLp.ofLp y) = ℓ ^ 3 * ρ.toFun (ℓ • y)

variable {D : CD} {ρ : Mollifier R3} {ℓ : ℝ} {a : ℝ} (ha : 0 < a)

/-- 单位尺度的场。 -/
noncomputable def Xm (D : CD) (ρ : Mollifier R3) (ℓ : ℝ) (φ : Field R3) (y : E3) : ℝ := (a * ℓ) ^ D.Δ * ρ.smear ha φ ((a * ℓ) • WithLp.toLp 2 y)

lemma Xm_cont (φ : Field R3) : Continuous (Xm ha D ρ ℓ φ) := by
  have h0 : Continuous fun y : E3 => (WithLp.toLp 2 y : R3) := PiLp.continuous_toLp 2 _
  have h : Continuous fun y : E3 => (a * ℓ) • (WithLp.toLp 2 y : R3) := (continuous_const_smul (a * ℓ)).comp h0
  exact continuous_const.mul ((smear_cont ρ ha φ).comp h)

lemma Xm_meas (y : E3) : Measurable fun φ => Xm ha D ρ ℓ φ y := ((smear_meas ρ ha).comp (measurable_id.prodMk measurable_const)).const_mul _

/-- 线性组合对应的试验函数。 -/
noncomputable def hph (ρ : Mollifier R3) (ℓ : ℝ) (S : Finset E3) (t : S → ℝ) : 𝓢(R3, ℝ) := ∑ q : S, t q • tr ((a * ℓ) • WithLp.toLp 2 (q : E3)) (r0 ρ ha)

lemma hph_apply (S : Finset E3) (t : S → ℝ) (w : R3) : hph ha ρ ℓ S t w = ∑ q : S, t q * (a⁻¹ ^ 3 * ρ.toFun (a⁻¹ • ((a * ℓ) • WithLp.toLp 2 (q : E3) - w))) := by
  let ev : 𝓢(R3, ℝ) →+ ℝ := { toFun := fun f => f w, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : ev (hph ha ρ ℓ S t) = ∑ q : S, ev (t q • tr ((a * ℓ) • WithLp.toLp 2 (q : E3)) (r0 ρ ha)) := by rw [hph, map_sum]
  refine h1.trans (Finset.sum_congr rfl fun q _ => ?_)
  show t q * (ρ.shift a 0 (w - (a * ℓ) • WithLp.toLp 2 (q : E3))) = _
  rw [Mollifier.shift, show Module.finrank ℝ R3 = 3 by simp, zero_sub, neg_sub]

lemma hph_cov (hρ : RhoOf D ρ ℓ) (hℓ : 0 < ℓ) (S : Finset E3) (t : S → ℝ) : covForm D.Δ (hph ha ρ ℓ S t) = (a * ℓ) ^ (-(2 * D.Δ)) * covForm D.Δ (D.hsum S t) := by
  have hs : 0 < a * ℓ := by positivity
  refine covForm_scale hs _ _ fun w => ?_
  rw [hph_apply, CD.hsum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hsc_apply]
  have e1 : (q : E3) - WithLp.ofLp ((a * ℓ)⁻¹ • w) = WithLp.ofLp (WithLp.toLp 2 (q : E3) - (a * ℓ)⁻¹ • w) := rfl
  have e2 : ℓ • (WithLp.toLp 2 (q : E3) - (a * ℓ)⁻¹ • w) = a⁻¹ • ((a * ℓ) • WithLp.toLp 2 (q : E3) - w) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    congr 2 <;> field_simp
  rw [e1, hρ, e2]
  field_simp

/-- **两种场在有限个点的联合分布相同。** -/
theorem law_eq {m : Md} (hD : m.s.D = D) (hρ : RhoOf D ρ ℓ) (hℓ : 0 < ℓ) (hr : Rad (D.g : E3 → ℝ)) (hn : D.Nrm) {μ : Measure (Field R3)} (hμ : IsFractionalGaussian D.Δ μ)
    (S : Finset E3) (hS : ∀ y ∈ S, ‖y‖ < m.Rg) :
    μ.map (fun φ (p : S) => Xm ha D ρ ℓ φ p) = m.P.map (fun u (p : S) => (m.φ u : E3 → ℝ) p) := by
  subst hD
  classical
  have := hμ.1
  have hs : 0 < a * ℓ := by positivity
  have m1 : Measurable fun (φ : Field R3) (p : S) => Xm ha m.s.D ρ ℓ φ p := measurable_pi_lambda _ fun p => Xm_meas ha _
  have m2 : Measurable fun (u : m.Om) (p : S) => (m.φ u : E3 → ℝ) p := measurable_pi_lambda _ fun p => (meas_iff.1 m.φ_meas) p
  have p1 := Measure.isProbabilityMeasure_map (μ := μ) m1.aemeasurable
  have p2 := Measure.isProbabilityMeasure_map (μ := m.P) m2.aemeasurable
  refine Measure.ext_of_charFunDual (funext fun l => ?_)
  set t : S → ℝ := fun i => l (Pi.single i 1) with ht
  have hl : ∀ v : S → ℝ, l v = ∑ i, t i * v i := fun v => by
    have h1 : v = ∑ i, v i • (Pi.single i (1 : ℝ) : S → ℝ) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    conv_lhs => rw [h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_apply, charFunDual_apply, integral_map m1.aemeasurable (by fun_prop), integral_map m2.aemeasurable (by fun_prop)]
  simp only [hl]
  -- 左边
  have e1 : ∀ φ : Field R3, ∑ i : S, t i * Xm ha m.s.D ρ ℓ φ i = φ ((a * ℓ) ^ m.s.D.Δ • hph ha ρ ℓ S t) := fun φ => by
    rw [map_smul, hph, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, Xm, smear_eq]
    show t i * ((a * ℓ) ^ m.s.D.Δ * φ _) = _
    ring
  have e2 := hμ.2 ((a * ℓ) ^ m.s.D.Δ • hph ha ρ ℓ S t)
  have e3 : covForm m.s.D.Δ ((a * ℓ) ^ m.s.D.Δ • hph ha ρ ℓ S t) = covForm m.s.D.Δ (m.s.D.hsum S t) := by
    rw [covForm_smul, hph_cov ha hρ hℓ, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    rw [show m.s.D.Δ * ((2 : ℕ) : ℝ) + -(2 * m.s.D.Δ) = 0 by push_cast; ring, Real.rpow_zero, one_mul]
  rw [e3] at e2
  simp only [e1]
  simp only [mul_comm Complex.I] at e2
  rw [e2]
  -- 右边
  have e4 : ∫ u, Complex.exp (((∑ i : S, t i * (m.φ u : E3 → ℝ) i : ℝ) : ℂ) * Complex.I) ∂m.P = Complex.exp (-(m.N (Md.kvs m S t) : ℂ) / 2) := by
    rw [← m.X_char]
    exact integral_congr_ae ((Md.kvs_X m S hS t).mono fun u hu => by beta_reduce; rw [hu])
  have e5 : m.N (Md.kvs m S t) = covForm m.s.D.Δ (m.s.D.hsum S t) := by
    have h1 := Md.kvs_N m S hS t
    rw [m.s.D.kS_cov hr hn] at h1
    have h2 : 0 ≤ covForm m.s.D.Δ (m.s.D.hsum S t) := integral_nonneg fun k => by have := Real.pi_pos; positivity
    exact (ENNReal.ofReal_eq_ofReal_iff (m.N_nonneg _) h2).1 h1
  rw [e4, e5]

end FC

end Flow

end ConformalPhi4
