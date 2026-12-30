import ConformalPhi4.WardWickMoment
import ConformalPhi4.WardCanonicalFluct

/-! Bare Wick polynomials on the actual Gaussian probability space. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}

inductive Power where
  | linear
  | square
  | fourth
  deriving DecidableEq

def Power.degree : Power → ℕ
  | .linear => 1
  | .square => 2
  | .fourth => 4

def Power.poly : Power → ℝ → ℝ → ℝ
  | .linear => fun _ t => t
  | .square => wick2
  | .fourth => wick4

theorem Power.homogeneous (j : Power) (s c x : ℝ) :
    j.poly (s^2*c) (s*x) = s^j.degree * j.poly c x := by
  cases j <;> simp [poly,degree,wick2,wick4] <;> ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {v : ℝ}

theorem gaussian (hY : HasGaussianLaw Y μ) (h₀ : ∫ x, Y x ∂μ = 0)
    (hv : ∫ x, Y x ^ 2 ∂μ = v) (j : Power) (c a : ℝ) :
    Integrable (fun x => j.poly c (Y x+a)) μ ∧
    (∫ x, j.poly c (Y x+a) ∂μ) = j.poly (c-v) a := by
  obtain ⟨hi,h₃,h₄⟩ := centered_moments hY h₀
  rw [hv] at h₄
  have h₁ := hY.integrable
  have h₂ := hi 2
  cases j with
  | linear =>
    refine ⟨h₁.add (integrable_const a),?_⟩
    simp [Power.poly,integral_add h₁ (integrable_const a),h₀]
  | square =>
    have hh : (fun x => wick2 c (Y x+a)) =
        fun x => Y x^2 + 2*a*Y x + wick2 c a := by funext; unfold wick2; ring
    simp only [Power.poly,hh]
    have hm := h₁.const_mul (2*a)
    refine ⟨(h₂.add hm).add (integrable_const _),?_⟩
    erw [integral_add (h₂.add hm) (integrable_const _),integral_add h₂ hm,integral_const_mul,hv,h₀]
    simp [wick2]; ring
  | fourth =>
    let A := 4*a
    let B := 6*(a^2-c)
    let C := 4*a^3-12*c*a
    have hh : (fun x => wick4 c (Y x+a)) = fun x =>
        Y x^4 + A*Y x^3 + B*Y x^2 + C*Y x + wick4 c a := by
      funext; unfold wick4 A B C; ring
    simp only [Power.poly,hh]
    have ha := (hi 3).const_mul A
    have hb := h₂.const_mul B
    have hc := h₁.const_mul C
    have h := ((hi 4).add ha).add hb
    refine ⟨(h.add hc).add (integrable_const _),?_⟩
    erw [integral_add (h.add hc) (integrable_const _),integral_add h hc,
      integral_add ((hi 4).add ha) hb,integral_add (hi 4) ha]
    simp only [integral_const_mul,h₄,h₃,hv,h₀]
    simp [wick4,B]; ring

lemma split (D : CovarianceData K₁ σ L e) :
    (D.C : E3 → ℝ) 0 - (D.Γ : E3 → ℝ) 0 = ctAt L e D.cov := by
  rw [D.covariance_split,smul_zero,add_sub_cancel_left,ctAt,scalingDimension,
    show -(2*((3-e)/4)) = -(3-e)/2 by ring]

theorem mean (M : FluctuationLaw D) (z : E3) (j : Power) (a : ℝ) :
    let f := fun ζ : Sm => j.poly ((D.C : E3 → ℝ) 0) ((ζ : E3 → ℝ) z + a)
    Integrable f M.P ∧ (∫ ζ, f ζ ∂M.P) = j.poly (ctAt L e D.cov) a := by
  have := M.probability
  have h₂ : (∫ ζ, ((ζ : E3 → ℝ) z)^2 ∂M.P) = (D.Γ : E3 → ℝ) 0 := by
    simpa only [pow_two,sub_self] using M.covariance z z
  have h := gaussian (M.gaussian.hasGaussianLaw_eval z) (M.centered z) h₂ j ((D.C : E3 → ℝ) 0) a
  rw [split] at h
  exact h

theorem scaled_mean (M : FluctuationLaw D) (ho : Odd L) (z : E3) (j : Power) (a : ℝ) :
    let s := (L:ℝ)^(-scalingDimension e)
    (∫ ζ, j.poly ((D.C : E3 → ℝ) 0) ((ζ : E3 → ℝ) z + s*a) ∂M.P) =
      s^j.degree * j.poly ((D.Cp : E3 → ℝ) 0) a := by
  intro s
  have hp : (0:ℝ) < L := by exact_mod_cast ho.pos
  have h : ctAt L e D.cov = s^2 * (D.Cp : E3 → ℝ) 0 := by
    unfold s
    rw [ctAt,← Real.rpow_mul_natCast hp.le,show -(scalingDimension e)*(↑(2:ℕ):ℝ) =
        -(2*scalingDimension e) by push_cast; ring]
  rw [(mean M z j (s*a)).2,h,Power.homogeneous]

end
end ConformalPhi4.BMS.Wick
