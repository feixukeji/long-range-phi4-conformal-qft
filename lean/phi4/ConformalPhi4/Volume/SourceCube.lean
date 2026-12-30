import ConformalPhi4.Volume.MarkedAverage

/-! A uniform normalization of the first marked weight. -/
open Finset MeasureTheory ProbabilityTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical

variable {a : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε : ℝ} {A : D.Dynamics P ε} {j : E3 → ℝ} {γ : Measure Sm}

def markScale (_A : D.Dynamics P ε) (j : E3 → ℝ) :=
  Real.exp (D.P (scalingDimension ε) (P.L:ℝ)⁻¹ 1 0 * (mass j)^2)

def sourceEnvelope (A : D.Dynamics P ε) (j : E3 → ℝ) (γ : Measure Sm) (ζ : Sm) :=
  max 1 (‖normalized γ j ζ‖ / markScale A j)

lemma markScale_pos (A : D.Dynamics P ε) (j : E3 → ℝ) : 0 < markScale A j := Real.exp_pos _

lemma normalized_le (A : D.Dynamics P ε) (j : E3 → ℝ) (γ : Measure Sm) (ζ : Sm) :
    ‖normalized γ j ζ‖ ≤ markScale A j * sourceEnvelope A j γ ζ := by
  rw [mul_comm]
  exact (div_le_iff₀ (markScale_pos A j)).mp (le_max_right _ _)

theorem source_cube (A : D.Dynamics P ε) (law : ShellLaw D (scalingDimension ε) a P.L γ)
    (hj : Ward1.BC j) : CubeBound γ (sourceEnvelope A j γ) := by
  have := law.1
  obtain ⟨hg,hz,hv⟩ := smear_gaussian P.odd.pos law hj
  rw [pow_one] at hv
  let X := smearSource j
  let F := Source.factor γ X 3
  obtain ⟨hi,he⟩ := Source.factor_mean hg hz 3
  have hn (ζ) : ‖normalized γ j ζ‖^3 = Real.exp (3*Var[X;γ]) * F ζ := by
    rw [normalized,Complex.norm_exp,← Real.exp_nat_mul]
    unfold F Source.factor X
    rw [← Real.exp_add]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.div_ofNat_re,Nat.cast_ofNat]
    congr 1; ring
  have hle (ζ) : sourceEnvelope A j γ ζ ^ 3 ≤ 1 + F ζ := by
    have hp : 0 ≤ F ζ := (Real.exp_pos _).le
    unfold sourceEnvelope
    rcases le_total (‖normalized γ j ζ‖ / markScale A j) 1 with h|h
    · rw [max_eq_left h,one_pow]; exact le_add_of_nonneg_right hp
    rw [max_eq_right h,div_pow,hn,div_le_iff₀ (pow_pos (markScale_pos A j) _)]
    have h₁ : Real.exp (3*Var[X;γ]) ≤ markScale A j ^ 3 := by
      rw [markScale,← Real.exp_nat_mul,Nat.cast_ofNat]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv (by norm_num))
    rw [mul_comm (1+_)]
    exact mul_le_mul h₁ (le_add_of_nonneg_left zero_le_one) hp (pow_pos (markScale_pos A j) _).le
  have hu : Integrable (fun ζ => 1 + F ζ) γ := (integrable_const _).add hi
  have hm : Measurable (normalized γ j) :=
    ((smearSource_measurable hj).complex_ofReal.sub_const _).cexp
  have ht : Measurable (sourceEnvelope A j γ) :=
    measurable_const.max (hm.norm.div_const _)
  have hr : Integrable (fun ζ => sourceEnvelope A j γ ζ ^ 3) γ := by
    refine hu.mono' (ht.pow_const _).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (show 0 ≤ sourceEnvelope A j γ ζ from zero_le_one.trans (le_max_left _ _)) _)]
    exact hle _
  refine ⟨fun _ => le_max_left _ _,hr,(integral_mono hr hu hle).trans ?_⟩
  rw [integral_add (integrable_const _) hi,he]
  simp; norm_num

end
end ConformalPhi4.Volume
