/-
归一化常数的下界（Jensen 不等式）：`ln (2/Z₀) ≤ C ρ₀³`。
-/
import ConformalPhi4.FamA

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

lemma x4_exp (x : ℝ) : x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-x)]
    · linarith [Real.exp_pos x]
  have h3 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [h3, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num)] at h1
  linarith

namespace Md

open Classical in
section

variable {m : Md}

/-- 线性泛函的四阶矩。 -/
lemma X_four (w : CD.HW) : ∫⁻ u, ENNReal.ofReal (m.X w u ^ 4) ∂m.P ≤ ENNReal.ofReal (48 * Real.exp (‖w‖ ^ 2 / 2)) := by
  have hN := m.N_le w
  have h1 : ∀ᵐ u ∂m.P, ENNReal.ofReal (m.X w u ^ 4) ≤ ENNReal.ofReal 24 * ENNReal.ofReal (Real.exp (m.X w u)) + ENNReal.ofReal 24 * ENNReal.ofReal (Real.exp (m.X (-w) u)) := by
    filter_upwards [m.X_comb (-1) 0 w 0] with u hu
    have e : m.X (-w) u = -m.X w u := by
      rw [show (-1 : ℝ) • w + (0 : ℝ) • (0 : CD.HW) = -w by simp] at hu; rw [hu]; ring
    rw [e, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((x4_exp _).trans (le_of_eq (by ring)))
  have hm : ∀ w, Measurable fun u => ENNReal.ofReal (Real.exp (m.X w u)) := fun w => (m.X_meas w).exp.ennreal_ofReal
  refine (lintegral_mono_ae h1).trans ?_
  have m1 : Measurable fun u => ENNReal.ofReal 24 * ENNReal.ofReal (Real.exp (m.X w u)) := (hm w).const_mul _
  rw [lintegral_add_left m1, lintegral_const_mul _ (hm w), lintegral_const_mul _ (hm (-w)), m.X_exp, m.X_exp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := m.N_le (-w)
  rw [norm_neg] at h2
  have h3 : Real.exp (m.N w / 2) ≤ Real.exp (‖w‖ ^ 2 / 2) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (m.N (-w) / 2) ≤ Real.exp (‖w‖ ^ 2 / 2) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- 一点处的四阶矩。 -/
noncomputable def c4g (s : SD) : ℝ := 48 * Real.exp (s.D.cK [] / 2)

lemma c4g_pos (s : SD) : 0 < c4g s := by unfold c4g; positivity

lemma φ_four {x : E3} (hx : ‖x‖ < m.Rg) : ∫⁻ u, ENNReal.ofReal ((m.φ u : E3 → ℝ) x ^ 4) ∂m.P ≤ ENNReal.ofReal (c4g m.s) := by
  have h1 : ∀ᵐ u ∂m.P, ENNReal.ofReal ((m.φ u : E3 → ℝ) x ^ 4) = ENNReal.ofReal (m.X (m.s.D.kv [] x) u ^ 4) := (m.φ_X [] hx).mono fun u hu => by
    have hu' : (m.φ u : E3 → ℝ) x = m.X (m.s.D.kv [] x) u := hu
    rw [hu']
  rw [lintegral_congr_ae h1]
  refine (X_four _).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : ‖m.s.D.kv [] x‖ ^ 2 ≤ m.s.D.cK [] := nrm_le _ (m.s.D.cK_nonneg []) (m.s.D.kS_sq [] x)
  unfold c4g
  have : Real.exp (‖m.s.D.kv [] x‖ ^ 2 / 2) ≤ Real.exp (m.s.D.cK [] / 2) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- 单位块上的四次积分。 -/
noncomputable def q4 (x : Blk) (φ : Sm) : ℝ := ∫ y in FC.Cq 1 x, (φ : E3 → ℝ) y ^ 4

lemma Cq1_eq (x : Blk) : FC.Cq 1 x = Set.pi univ fun k => Icc ((ctr 1 x k : ℝ) - 1 / 2) ((ctr 1 x k : ℝ) + 1 / 2) := by
  ext y
  simp only [FC.Cq, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, mem_Icc, Nat.cast_one, one_pow]
  exact forall_congr' fun k => by rw [abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- 对空间积分。 -/
lemma q4_exp {x : Blk} (hx : ∀ y ∈ FC.Cq 1 x, ‖y‖ < m.Rg) : ∫⁻ u, ENNReal.ofReal (q4 x (m.φ u)) ∂m.P ≤ ENNReal.ofReal (c4g m.s) := by
  have hS : MeasurableSet (FC.Cq 1 x) := by rw [Cq1_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcp : IsCompact (FC.Cq 1 x) := by rw [Cq1_eq]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hv : volume (FC.Cq 1 x) = 1 := by
    rw [Cq1_eq, volume_pi_pi]; simp only [Real.volume_Icc]
    have : ∀ k : Fin 3, ENNReal.ofReal ((ctr 1 x k : ℝ) + 1 / 2 - ((ctr 1 x k : ℝ) - 1 / 2)) = 1 := fun k => by rw [← ENNReal.ofReal_one]; congr 1; ring
    simp only [this, Finset.prod_const_one]
  have e1 : ∀ u, ENNReal.ofReal (q4 x (m.φ u)) = ∫⁻ y in FC.Cq 1 x, ENNReal.ofReal ((m.φ u : E3 → ℝ) y ^ 4) := fun u =>
    ofReal_integral_eq_lintegral_ofReal (((sm_cont (m.φ u)).pow 4).continuousOn.integrableOn_compact hcp) (ae_of_all _ fun y => by positivity)
  have hj : Measurable (Function.uncurry fun (u : m.Om) (y : E3) => ENNReal.ofReal ((m.φ u : E3 → ℝ) y ^ 4)) :=
    ((joint_meas.comp ((m.φ_meas.comp measurable_fst).prodMk measurable_snd)).pow_const 4).ennreal_ofReal
  rw [lintegral_congr e1, lintegral_lintegral_swap hj.aemeasurable]
  refine (setLIntegral_mono measurable_const fun y hy => φ_four (hx y hy)).trans ?_
  rw [setLIntegral_const, hv, mul_one]

end

end Md

end FC

end Flow

end ConformalPhi4
