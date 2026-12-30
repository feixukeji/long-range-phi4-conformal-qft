/-
主模型的场的有限维分布：中心高斯，方差是噪声向量的范数平方。
-/
import ConformalPhi4.MdlCov
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

namespace Md

open Classical in
section

variable (m : Md)

/-- 支在噪声区域内的向量，方差等于范数平方。 -/
lemma N_eq {v : CD.HW} (hv : ∀ᵐ p ∂(volume : Measure (ℝ × E3)), p ∉ m.U → (v : ℝ × E3 → ℝ) p = 0) : m.N v = ‖v‖ ^ 2 := by
  have hi : Integrable (fun p => (v : ℝ × E3 → ℝ) p * (v : ℝ × E3 → ℝ) p) volume := (Lp.memLp v).integrable_mul (Lp.memLp _)
  have hn : ‖v‖ ^ 2 = ∫ p, (v : ℝ × E3 → ℝ) p * (v : ℝ × E3 → ℝ) p := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ⟪(v : ℝ × E3 → ℝ) p, (v : ℝ × E3 → ℝ) p⟫ = _
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
  have e2 : ∀ (A : Set (ℝ × E3)) (hA : MeasurableSet A), ‖CD.vA A hA v‖ ^ 2 = ∫ p in A, (v : ℝ × E3 → ℝ) p * (v : ℝ × E3 → ℝ) p := fun A hA => by
    rw [← real_inner_self_eq_norm_sq, CD.vA_inner2, CD.vA_inner]
  unfold N rc rT
  simp only [e2]
  rw [m.int_split hi, hn]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [hv] with p hp h
  rw [hp h, zero_mul]

/-- 线性泛函的分布。 -/
lemma X_law (w : CD.HW) : m.P.map (m.X w) = gaussianReal 0 (m.N w).toNNReal := by
  have hN := m.N_nonneg w
  have hNt : ∀ t : ℝ, m.N (t • w) = t ^ 2 * m.N w := fun t => by
    unfold N rc rT
    have h1 : ∀ (A : Set (ℝ × E3)) (hA : MeasurableSet A), ‖CD.vA A hA (t • w)‖ ^ 2 = t ^ 2 * ‖CD.vA A hA w‖ ^ 2 := fun A hA => by
      have := CD.vA_add (A := A) (hA := hA) t 0 w w
      rw [zero_smul, zero_smul, add_zero, add_zero] at this
      rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [h1]; rw [← Finset.mul_sum, ← mul_add]
  have hX : ∀ t : ℝ, ∫⁻ u, ENNReal.ofReal (Real.exp (t * m.X w u)) ∂m.P = ENNReal.ofReal (Real.exp (t ^ 2 * m.N w / 2)) := fun t => by
    rw [← hNt, ← m.X_exp (t • w)]
    refine lintegral_congr_ae ((m.X_comb t 0 w w).mono fun u hu => ?_)
    rw [zero_smul, add_zero, zero_mul, add_zero] at hu
    beta_reduce; rw [hu]
  have mX : ∀ t : ℝ, AEStronglyMeasurable (fun u => Real.exp (t * m.X w u)) m.P := fun t => (((m.X_meas w).const_mul t).exp).aestronglyMeasurable
  have hI : ∀ t : ℝ, Integrable (fun u => Real.exp (t * m.X w u)) m.P := fun t => by
    refine ⟨mX t, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => (Real.exp_pos _).le), hX]
    exact ENNReal.ofReal_lt_top
  have hmgf : mgf (m.X w) m.P = mgf id (gaussianReal 0 (m.N w).toNNReal) := funext fun t => by
    have h2 : mgf id (gaussianReal 0 (m.N w).toNNReal) t = Real.exp (t ^ 2 * m.N w / 2) := by
      rw [mgf_id_gaussianReal]; congr 1; rw [Real.coe_toNNReal _ hN]; ring
    rw [h2, mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => (Real.exp_pos _).le) (mX t), hX, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hset : integrableExpSet (m.X w) m.P = univ := eq_univ_of_forall hI
  have h3 := eqOn_complexMGF_of_mgf hmgf
  rw [hset, interior_univ] at h3
  have h4 : complexMGF (m.X w) m.P = complexMGF id (gaussianReal 0 (m.N w).toNNReal) := funext fun z => h3 (mem_univ z.re)
  have h5 := Measure.ext_of_complexMGF_eq (m.X_meas w).aemeasurable aemeasurable_id h4
  rwa [Measure.map_id] at h5

/-- 特征函数。 -/
lemma X_char (w : CD.HW) : ∫ u, Complex.exp ((m.X w u : ℂ) * Complex.I) ∂m.P = Complex.exp (-(m.N w : ℂ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := (m.N w).toNNReal) 1
  rw [← m.X_law w, charFun_apply_real, integral_map (m.X_meas w).aemeasurable (by fun_prop)] at h
  simp only [Complex.ofReal_one, one_mul] at h
  rw [h]; congr 1
  rw [Real.coe_toNNReal _ (m.N_nonneg w)]; push_cast; ring

/-- 有限线性组合的噪声向量。 -/
noncomputable def kvs (S : Finset E3) (t : S → ℝ) : CD.HW := ∑ p : S, t p • m.s.D.kv [] p

lemma kvs_X (S : Finset E3) (hS : ∀ y ∈ S, ‖y‖ < m.Rg) (t : S → ℝ) : ∀ᵐ u ∂m.P, ∑ p : S, t p * (m.φ u : E3 → ℝ) p = m.X (kvs m S t) u := by
  have key : ∀ T : Finset S, ∀ᵐ u ∂m.P, ∑ p ∈ T, t p * (m.φ u : E3 → ℝ) p = m.X (∑ p ∈ T, t p • m.s.D.kv [] p) u := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      filter_upwards [m.X_comb 0 0 0 0] with u hu
      rw [zero_smul, add_zero, zero_mul, add_zero] at hu
      rw [Finset.sum_empty, Finset.sum_empty, hu]
    | insert q T hq ih =>
      filter_upwards [ih, m.X_comb (t q) 1 (m.s.D.kv [] q) (∑ p ∈ T, t p • m.s.D.kv [] p), m.φ_X [] (hS q q.2)] with u h1 h2 h3
      rw [Finset.sum_insert hq, Finset.sum_insert hq, h1]
      rw [one_smul, one_mul] at h2
      have h3' : (m.φ u : E3 → ℝ) q = m.X (m.s.D.kv [] q) u := h3
      rw [h2, h3']
  exact key Finset.univ

/-- 点值形式。 -/
lemma kvs_ae (S : Finset E3) (t : S → ℝ) : ∀ᵐ p ∂(volume : Measure (ℝ × E3)), (kvs m S t : ℝ × E3 → ℝ) p = ∑ q : S, t q * m.s.D.kS [] q p := by
  have key : ∀ T : Finset S, ∀ᵐ p ∂(volume : Measure (ℝ × E3)), ((∑ q ∈ T, t q • m.s.D.kv [] q : CD.HW) : ℝ × E3 → ℝ) p = ∑ q ∈ T, t q * m.s.D.kS [] q p := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × E3))] with p hp
      rw [Finset.sum_empty, Finset.sum_empty, hp]; rfl
    | insert q T hq ih =>
      filter_upwards [ih, Lp.coeFn_add (t q • m.s.D.kv [] q) (∑ p ∈ T, t p • m.s.D.kv [] p), Lp.coeFn_smul (t q) (m.s.D.kv [] q), (m.s.D.kS_mem [] q).coeFn_toLp] with p h1 h2 h3 h4
      rw [Finset.sum_insert hq, Finset.sum_insert hq, h2, Pi.add_apply, h1, h3, Pi.smul_apply, smul_eq_mul]
      congr 2
  exact key Finset.univ

/-- 方差的公式。 -/
lemma kvs_N (S : Finset E3) (hS : ∀ y ∈ S, ‖y‖ < m.Rg) (t : S → ℝ) : ENNReal.ofReal (m.N (kvs m S t)) = ∫⁻ p : ℝ × E3, ENNReal.ofReal ((∑ q : S, t q * m.s.D.kS [] q p) ^ 2) := by
  have h1 : m.N (kvs m S t) = ‖kvs m S t‖ ^ 2 := m.N_eq (by
    filter_upwards [kvs_ae m S t] with p hp h
    rw [hp]; exact Finset.sum_eq_zero fun q _ => by rw [m.U_cov [] (hS q q.2) h, mul_zero])
  have hi : Integrable (fun p => (kvs m S t : ℝ × E3 → ℝ) p ^ 2) volume := (Lp.memLp (kvs m S t)).integrable_sq
  have hn : ‖kvs m S t‖ ^ 2 = ∫ p, (kvs m S t : ℝ × E3 → ℝ) p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    show ⟪(kvs m S t : ℝ × E3 → ℝ) p, (kvs m S t : ℝ × E3 → ℝ) p⟫ = _
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [h1, hn, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => sq_nonneg _)]
  exact lintegral_congr_ae ((kvs_ae m S t).mono fun p hp => by beta_reduce; rw [hp])

end

end Md

end FC

end Flow

end ConformalPhi4
