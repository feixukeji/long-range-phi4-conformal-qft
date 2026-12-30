import ConformalPhi4.BMSFlowRemainder

/-! 从耦合的一步中扣除显式二次项，仅对剩余的抽取项使用 Cauchy 估计。 -/

open MeasureTheory
namespace ConformalPhi4.BMS.RG
noncomputable section
open Flow Flow.FC

variable (s : RG)
abbrev err := (1 + 6 * s.K₁) * (s.K₀ * (s.L : ℝ) ^ (-5 : ℝ) *
  s.gbar ^ (11/4 - 1/64 : ℝ))
abbrev aMax := s.K₀ * Real.log s.L
abbrev bMax := s.K₀ * (s.L : ℝ) ^ (3/2 : ℝ)

namespace Shell
variable {s} (J : s.Shell)

def av := 36 * ∫ y, covariancePower s.L s.d J.D.cov 2 y
def bv := 48 * ∫ y, covariancePower s.L s.d J.D.cov 3 y

def eg (x : s.Input) : ℂ :=
  (J.step x).g - (s.q : ℂ) * x.g + ((s.q ^ 2 * J.av : ℝ) : ℂ) * x.g ^ 2
def em (x : s.Input) : ℂ :=
  (J.step x).m - (s.lam : ℂ) * x.m + ((s.q ^ 2 * J.bv : ℝ) : ℂ) * x.g ^ 2

theorem cp_bound : |J.D.cov.Cp 0| ≤ s.K₁ := by
  have h := (J.D.shortDistance 0 (zeroIndex 2).property 0
    (by simp [euclideanLength])).2
  rw [pa_zero] at h
  exact h

theorem coefficients (B : s.Box) : |J.av| ≤ s.aMax ∧ |J.bv| ≤ s.bMax :=
  J.H.covarianceCoefficient_bounds ((mul_pos (by norm_num) s.wp).le.trans B.kernel) s.gp

set_option maxHeartbeats 1200000 in
theorem correction (x : s.Input) (hx : s.Adm x) : ‖J.eg x‖ ≤ s.err ∧ ‖J.em x‖ ≤ s.err := by
  let aR := stepRCoef s.L s.ε J.D.cov J.M.P x
  let c4 := (s.q : ℂ) * ∑ X ∈ sm s.L FSp.Δ₀, aR X 0
  let c2 := (s.lam : ℂ) * ∑ X ∈ sm s.L FSp.Δ₀, aR X 1
  let b := s.K₀ * (s.L : ℝ) ^ (-5 : ℝ) * s.gbar ^ (11/4 - 1/64 : ℝ)
  have hc : ‖c4‖ + ‖c2‖ ≤ b :=
    (J.H.stepCoefficients (1/64) x (by norm_num) (by norm_num) hx).1
  have hc4 := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hc
  have hc2 := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hc
  have hb := (norm_nonneg _).trans hc4
  have hk := (abs_nonneg _).trans J.cp_bound
  have hg : J.eg x = -c4 := by
    have hq : 3 - 4 * s.d = s.ε := by unfold d scalingDimension; ring
    have ht : -(2 * s.d) = -(3 - s.ε) / 2 := by unfold d scalingDimension; ring
    dsimp only [eg, step, concreteStep, nextCouplings, c4, aR, stepRCoef, id, av]
    rw [hq, ht]
    unfold q
    push_cast
    ring
  have hm : J.em x = -c2 - 6 * (J.D.cov.Cp 0 : ℂ) * c4 := by
    have h := concreteStep_mass_correction (D := J.D) (M := J.M) (hL := s.odd) x J.v
    change (J.step x).m - (s.lam : ℂ) * x.m =
      -(s.q : ℂ) ^ 2 * (J.bv : ℂ) * x.g ^ 2 - c2 - 6 * (J.D.cov.Cp 0 : ℂ) * c4 at h
    rw [em, h]
    push_cast
    ring
  rw [hg, hm, norm_neg]
  change _ ≤ (1 + 6 * s.K₁) * b ∧ _ ≤ (1 + 6 * s.K₁) * b
  rw [add_mul, one_mul]
  refine ⟨hc4.trans (le_add_of_nonneg_right (by positivity)), (norm_sub_le _ _).trans ?_⟩
  rw [norm_neg]
  refine add_le_add hc2 ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(6:ℂ)‖ = 6 by norm_num]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left J.cp_bound (by norm_num))
    hc4 (norm_nonneg _) (by positivity))

theorem correction_diff (B : s.Box) {u : s.Point} (hu : s.size u ≤ 1/4) (w : s.Point) :
    DifferentiableOn ℂ (fun z => J.eg (s.line u w z)) (lineDisk (s.size w)) ∧
    DifferentiableOn ℂ (fun z => J.em (s.line u w z)) (lineDisk (s.size w)) := by
  have h := J.H.stepAnalytic (1/64) (s.input u) (s.direction w) J.v
    (by norm_num) (by norm_num) J.hv
  have hg : DifferentiableOn ℂ (fun z => (s.line u w z).g) (lineDisk (s.size w)) := by
    unfold line affineInput
    dsimp
    fun_prop
  have hm : DifferentiableOn ℂ (fun z => (s.line u w z).m) (lineDisk (s.size w)) := by
    unfold line affineInput
    dsimp
    fun_prop
  exact ⟨((h.1.differentiableOn.mono (disk_in B hu w)).sub (hg.const_mul _)).add
    ((hg.pow 2).const_mul _),
    ((h.2.1.differentiableOn.mono (disk_in B hu w)).sub (hm.const_mul _)).add
    ((hg.pow 2).const_mul _)⟩

theorem correction_lip (B : s.Box) {u v : s.Point} (hu : s.size u ≤ 1/4) (hv : s.size v ≤ 1/4) :
    ‖J.eg (s.input v) - J.eg (s.input u)‖ ≤ 4 * s.err * s.size (v-u) ∧
    ‖J.em (s.input v) - J.em (s.input u)‖ ≤ 4 * s.err * s.size (v-u) := by
  by_cases he : s.size (v-u) = 0
  · have heq : v = u := sub_eq_zero.mp (s.size_eq_zero he)
    rw [he, heq, sub_self, sub_self, norm_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hd := (s.size_nn (v-u)).lt_of_ne (Ne.symm he)
  have hd' := s.size_sub hu hv
  have hn := (norm_nonneg _).trans (J.correction _ (s.input_adm B (by linarith : s.size u ≤ 1))).1
  have hb (z : ℂ) (hz : z ∈ lineDisk (s.size (v-u))) :=
    J.correction _ (s.line_adm B u (v-u) z (by change ‖z‖ * s.size (v-u) < 3/2 at hz; linarith))
  have ha := J.correction_diff B hu (v-u)
  have g := line_scalar_bound hd hd' hn ha.1 (fun z hz => (hb z hz).1)
  have m := line_scalar_bound hd hd' hn ha.2 (fun z hz => (hb z hz).2)
  rw [s.line_zero, s.line_one] at g m
  exact ⟨g,m⟩

theorem xi_eq (a : ℝ) (hfix : s.q - 1 = s.q ^ 2 * a * s.gbar) (u : s.Point) :
    J.flow.xi u = (J.eg (s.input u)).re - s.q ^ 2 * a * u.1 ^ 2 -
      s.q ^ 2 * (J.av - a) * (s.gbar + u.1) ^ 2 := by
  have he : (s.input u).g = ((s.gbar + u.1 : ℝ) : ℂ) := (Complex.ofReal_add ..).symm
  change (J.out u).g.re - s.gbar - (2 - s.q) * u.1 = _
  rw [eg, he, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  unfold out
  linear_combination (s.gbar + 2 * u.1) * hfix

theorem rho_eq (u : s.Point) :
    J.flow.rho u = (J.em (s.input u)).re - s.q ^ 2 * J.bv * (s.gbar + u.1) ^ 2 := by
  have he : (s.input u).g = ((s.gbar + u.1 : ℝ) : ℂ) := (Complex.ofReal_add ..).symm
  change (J.out u).m.re - s.lam * u.2.1 = _
  rw [em, he, show (s.input u).m = (u.2.1 : ℂ) from rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, add_sub_cancel_right]

end Shell
end
end ConformalPhi4.BMS.RG
