import ConformalPhi4.UV.Drift

/-! 将显式协方差幂从比较中剥离。未作任何平滑、逐点或
对角方向替换的余项范数恰是实现中 relabel 之前的两个 B12 范数。 -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff BMS Tiling
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

section
variable {W : Bool → Cov} {L : ℕ} {b d Δ : ℝ}

lemma power_integral (h : CovHyp W L (2*Δ) b d) (i : ℕ) :
    |(∫ x, covariancePower L Δ (W true) i x) -
      ∫ x, covariancePower L Δ (W false) i x| ≤ 8 * vpCost L Δ b i * d := by
  let f := fun j => covariancePower L Δ (W j) i
  let U := Metric.closedBall (0:E3) 1
  have hvol : volume U = ENNReal.ofReal 8 := by
    unfold U; rw [Real.volume_pi_closedBall _ zero_le_one]; norm_num
  have hz (j x) (hx : x ∉ U) : f j x = 0 := by
    unfold U at hx
    rw [mem_closedBall_zero_iff,not_le] at hx
    unfold f covariancePower
    rw [h.supp j x hx.le,sub_self]
  have hi (j) : IntegrableOn (f j) U := by
    let a := (L:ℝ)^(2*Δ)
    have ha := Real.rpow_nonneg (Nat.cast_nonneg L) (2*Δ)
    have hb := (abs_nonneg _).trans (h.Cp_le j 0)
    have hm : Measurable (f j) :=
      ((measurable_const.mul ((h.Cm j).comp (measurable_const_smul (L:ℝ)))).pow_const i).sub
        ((h.Cpm j).pow_const i)
    have hv : volume U ≠ ⊤ := hvol ▸ ENNReal.ofReal_ne_top
    refine (integrableOn_const (C := (a*b)^i + b^i) hv).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_pow,abs_pow,abs_mul,abs_of_nonneg ha]
    exact add_le_add (pow_le_pow_left₀ (mul_nonneg ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (h.C_le j _) ha) _) (pow_le_pow_left₀
        (abs_nonneg _) (h.Cp_le j _) _)
  have hu := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := U)
    (f := fun x => f true x - f false x) (by rw [hvol]; exact ENNReal.ofReal_lt_top)
    (fun x _ => (Real.norm_eq_abs _).le.trans (power_bound h i x))
  rw [Real.norm_eq_abs,Measure.real,hvol,ENNReal.toReal_ofReal (by norm_num),
    integral_sub (hi true) (hi false),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz true),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz false)] at hu
  exact hu.trans_eq (by ring)

end

namespace Step
variable {s : RG} {u : s.Point}

theorem norm_sub (I J : s.Shell) (hu : s.Adm (s.input u)) :
    ENNReal.ofReal ‖I.flow.U u - J.flow.U u‖ =
      max (s.E * s.F₁ ((I.out u).R - (J.out u).R)) (s.Z₁ ((I.out u).R - (J.out u).R)) := by
  have hsub : RemainderClass s.L 1 s.h s.κ s.t ((I.out u).R - (J.out u).R) :=
    (remainderSpace (hσ := s.hσ) s.L 1 s.h s.κ s.t).sub_mem (I.rem_out hu) (J.rem_out hu)
  apply s.rem_relabel hsub
  change (I.update u).val - (J.update u).val = _
  rw [I.update_val hu,J.update_val hu]
  funext X φ
  by_cases hX : IsPoly s.L 0 X <;> simp [relabelRemainder,hX]

lemma coordinates (I J : s.Shell) (u : s.Point) :
    (I.flow.f u - J.flow.f u).1 = (I.eg (s.input u)).re - (J.eg (s.input u)).re -
      s.q^2 * (I.av-J.av) * (s.gbar+u.1)^2 ∧
    (I.flow.f u - J.flow.f u).2.1 = (I.em (s.input u)).re - (J.em (s.input u)).re -
      s.q^2 * (I.bv-J.bv) * (s.gbar+u.1)^2 ∧
    (I.flow.f u - J.flow.f u).2.2.2 = I.v0-J.v0 := by
  have hg : (s.input u).g = ((s.gbar+u.1:ℝ):ℂ) := (Complex.ofReal_add ..).symm
  refine ⟨?_,?_,?_⟩
  · change (2-s.q)*u.1 + ((I.out u).g.re - s.gbar - (2-s.q)*u.1) -
      ((2-s.q)*u.1 + ((J.out u).g.re - s.gbar - (2-s.q)*u.1)) = _
    rw [RG.Shell.eg,RG.Shell.eg,hg]
    simp only [Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.ofReal_re,RG.Shell.out]
    ring
  · change s.lam*u.2.1 + I.flow.rho u - (s.lam*u.2.1 + J.flow.rho u) = _
    rw [I.rho_eq,J.rho_eq]; ring
  · exact add_sub_add_right_eq_sub _ _ _

end Step

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {O : Orbit P ε} {J : O.S.rg.Shell} {D : DCutoff}

theorem ReferenceShell.coefficients (h : ReferenceShell O D J) (hg : O.S.D.g = D.bump) :
    ∃ C ≥ (0:ℝ), ∀ k : ℕ, k ≠ 0 →
      |(O.J k).av - J.av| ≤ C * O.S.rg.decay k ∧
      |(O.J k).bv - J.bv| ≤ C * O.S.rg.decay k := by
  let c (i) := 8 * vpCost P.L (scalingDimension ε) (N.U * (1+N.W)) i
  refine ⟨max |36*c 2| |48*c 3|,(abs_nonneg _).trans (le_max_left _ _),fun k hk => ?_⟩
  have he := h.covariance hg hk
  have hd := (O.S.rg.decay_unit k).1
  constructor
  · unfold RG.Shell.av
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<36)]
    refine (mul_le_mul_of_nonneg_left (power_integral he 2) (by norm_num : (0:ℝ) ≤ 36)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _)) hd
  · unfold RG.Shell.bv
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<48)]
    refine (mul_le_mul_of_nonneg_left (power_integral he 3) (by norm_num : (0:ℝ) ≤ 48)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hd

/-- 所需的比较只剩余项抽取的两个读数及 R' 的两个喷射界。
第零层不在比较范围内。 -/
def JetComparison (O : Orbit P ε) (J : O.S.rg.Shell) :=
  ∃ C ≥ (0:ℝ), ∀ k : ℕ, k ≠ 0 →
    let R := ((O.J k).step (O.x k)).R - (J.step (O.x k)).R
    let e := C * O.S.rg.decay k
    |((O.J k).eg (O.x k)).re - (J.eg (O.x k)).re| ≤ e ∧
    |((O.J k).em (O.x k)).re - (J.em (O.x k)).re| ≤ e ∧
    O.S.rg.E * O.S.rg.F₁ R ≤ ENNReal.ofReal e ∧ O.S.rg.Z₁ R ≤ ENNReal.ofReal e

end
end ConformalPhi4.Flow.FC.UV
