/-
引理 15.12（对整个模型）：最粗的场在一点的导数的二阶矩。
-/
import ConformalPhi4.GloJ

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 对协方差的数据的要求。 -/
structure HΔ (s : SD) : Prop where
  rad : Rad (s.D.g : E3 → ℝ)
  Δ34 : 4 * s.D.Δ ≤ 3

/-- 分解的常数。 -/
noncomputable def Cdec (s : SD) (h : HΔ s) (n : ℕ) : ℝ := (s.D.vec_dec h.rad h.Δ34 s.Δ1 s.L1.le s.N n).choose

lemma Cdec_spec (s : SD) (h : HΔ s) (n : ℕ) : 1 ≤ Cdec s h n ∧ ∀ α : List (Fin 3), α.length ≤ n → ∀ t : ℝ, 1 ≤ t → ∀ (x₀ : E3) (d : ℝ), Cdec s h n * t ≤ d →
    ∃ (g : Sm) (hg : Cs g) (w₁ w₂ : HW), s.D.lm t α • s.D.kvT (s.L * t) α x₀ = w₁ + (s.D.Fs hg + w₂) ∧ (∀ y : E3, d < ‖y - x₀‖ → (g : E3 → ℝ) y = 0) ∧
    (∀ l : List (Fin 3), l.length ≤ s.N → ∀ y : E3, |(pw l g : E3 → ℝ) y| ≤ Cdec s h n * t ^ (s.D.Δ - 3) * t⁻¹ ^ l.length * vp t x₀ y) ∧
    ‖w₁‖ ^ 2 ≤ Cdec s h n ∧ ‖s.D.Fs hg‖ ^ 2 ≤ Cdec s h n ∧ ‖w₂‖ ^ 2 ≤ Cdec s h n * (t / d) ^ (438 / 100 : ℝ) ∧ ∀ x : E3, ⟪w₁, s.D.kv [] x⟫ = 0 :=
  (s.D.vec_dec h.rad h.Δ34 s.Δ1 s.L1.le s.N n).choose_spec

namespace CD

/-- 限制到集合上的向量，几乎处处相同时相等。 -/
lemma vA_congr {A : Set (ℝ × E3)} (hA : MeasurableSet A) {f g : ℝ × E3 → ℝ} (hf : MemLp f 2 (volume : Measure (ℝ × E3))) (hg : MemLp g 2 (volume : Measure (ℝ × E3)))
    (h : ∀ p ∈ A, f p = g p) : vA A hA hf.toLp = vA A hA hg.toLp := by
  rw [vA_toLp, vA_toLp]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp, indicator_of_mem hp, h p hp]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

lemma kvT_out (D : CD) {A : Set (ℝ × E3)} (hA : MeasurableSet A) (T : ℝ) (α : List (Fin 3)) (x : E3) (h : ∀ p ∈ A, T < p.1) : vA A hA (D.kvT T α x) = vA A hA (D.kv α x) :=
  vA_congr hA (D.kT_mem T α x) (D.kS_mem α x) fun p hp => indicator_of_mem (show p ∈ {p : ℝ × E3 | T < p.1} from h p hp) _

lemma kvT_in (D : CD) {A : Set (ℝ × E3)} (hA : MeasurableSet A) (T : ℝ) (α : List (Fin 3)) (x : E3) (h : ∀ p ∈ A, p.1 ≤ T) : vA A hA (D.kvT T α x) = 0 := by
  have h1 : ‖vA A hA (D.kvT T α x)‖ ^ 2 ≤ 0 := by
    rw [kvT, vA_toLp]
    refine nrm_le _ le_rfl (le_of_eq ?_)
    rw [ENNReal.ofReal_zero, lintegral_eq_zero_iff' (by
      exact (((D.kT_mem T α x).indicator hA).1.aemeasurable.pow_const 2).ennreal_ofReal)]
    refine ae_of_all _ fun p => ?_
    have h2 : A.indicator (D.kT T α x) p = 0 := by
      by_cases hp : p ∈ A
      · rw [indicator_of_mem hp]; exact indicator_of_notMem (show p ∉ {p : ℝ × E3 | T < p.1} from not_lt.2 (h p hp)) _
      · rw [indicator_of_notMem hp]
    simp [h2]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

end CD

namespace Md

open Classical in
section

variable {m : Md} {J : ℕ}

/-- 最粗的场在一点的导数是线性泛函 `X(1_{τ > L^{J+1}} k_{α,x})`。 -/
theorem bJ_X (hJ : J ≤ m.s.J) (α : List (Fin 3)) {x : E3} (hx : ‖x‖ < m.Rg) : ∀ᵐ u ∂m.P, (pw α (m.bJ J u) : E3 → ℝ) x = m.X (m.s.D.kvT ((m.s.L : ℝ) ^ (J + 1)) α x) u := by
  set T := (m.s.L : ℝ) ^ (J + 1) with hT
  set w := m.s.D.kvT T α x with hw
  have hL1 := m.s.L1
  have h1 : ∀ᵐ u ∂m.P, ∀ c : m.C, (pw α (m.s.D.Ic m.s.L c.1 (u.1 c).1) : E3 → ℝ) x = (lsv (m.rc c (m.s.D.kv α x))).lin (u.1 c).1 :=
    ae_all_iff.2 fun c => m.ae_cell c (by
      have h3 := (m.s.D.GG m.s.L c.1).pw_Li α x
      rw [m.s.D.ker_kv m.Lp c.1 α x] at h3; exact h3)
  have h2 : ∀ᵐ u ∂m.P, (pw α ((m.s.D.GB m.K).I u.2) : E3 → ℝ) x = (lsv (m.rT (m.s.D.kv α x))).lin u.2 := m.ae_B (by
      have h3 := (m.s.D.GB m.K).pw_Li α x
      have h4 := m.s.D.GB_kv m.K α (U := Metric.ball 0 m.Rg) Metric.isOpen_ball (fun y hy => m.hχ y (mem_ball_zero_iff.1 hy)) (mem_ball_zero_iff.2 hx)
      rw [h4] at h3
      exact h3)
  -- 高层
  have e1 : ∀ c : m.C, ¬ c.1.lev ≤ J → m.rc c w = m.rc c (m.s.D.kv α x) := fun c hc => m.s.D.kvT_out (cel_meas c.1) T α x fun p hp => by
    have h3 : (m.s.L : ℝ) ^ c.1.lev < p.1 := by
      have := hp.1; unfold Tl at this; rw [if_neg (by omega)] at this; exact this.1
    exact lt_of_le_of_lt (pow_le_pow_right₀ hL1.le (by omega)) h3
  -- 低层
  have e2 : ∀ c : m.C, c.1.lev ≤ J → m.rc c w = 0 := fun c hc => m.s.D.kvT_in (cel_meas c.1) T α x fun p hp =>
    (CD.Tl_le m.Lp hp.1).trans (pow_le_pow_right₀ hL1.le (by omega))
  have e3 : m.rT w = m.rT (m.s.D.kv α x) := m.s.D.kvT_out (gtT_meas m.K.T) T α x fun p hp => by
    have h4 : T ≤ m.K.T := by rw [m.hT]; exact pow_le_pow_right₀ hL1.le (by omega)
    exact lt_of_le_of_lt h4 hp
  have h7 : ∀ᵐ ξ ∂(stdγ ℕ), (lsv (0 : CD.HW)).lin ξ = 0 * (lsv (0 : CD.HW)).lin ξ + 0 * (lsv (0 : CD.HW)).lin ξ := LS.lin_comb _ fun n => by simp [lsv]
  have h8 : ∀ᵐ ξ ∂(stdγ ℕ), (lsv (0 : CD.HW)).lin ξ = 0 := h7.mono fun ξ hξ => by rw [hξ]; ring
  have h6 : ∀ᵐ u ∂m.P, ∀ c : m.C, (lsv (0 : CD.HW)).lin (u.1 c).1 = 0 := ae_all_iff.2 fun c => m.ae_cell c h8
  filter_upwards [h1, h2, h6] with u a1 a2 a3
  rw [bJ, map_add, map_sum]
  show (pw α ((m.s.D.GB m.K).I u.2) : E3 → ℝ) x + ((∑ c ∈ Finset.univ.filter (fun c : m.C => ¬ c.1.lev ≤ J), pw α (m.s.D.Ic m.s.L c.1 (u.1 c).1) : Sm) : E3 → ℝ) x = _
  rw [Submodule.coe_sum, Finset.sum_apply, a2, X, e3, add_comm]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.1.lev ≤ J
  · rw [if_neg (not_not.2 hc), e2 c hc, a3 c]
  · rw [if_pos hc, e1 c hc, a1 c]

end

end Md

end FC

end Flow

end ConformalPhi4
