import ConformalQFT.WightmanStrips
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Quantitative propagation of an exponentially small error from the
Wick slice. The loss in its exponential rate is polynomial in the
time bound and inverse distance to the boundary of the cone. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped Real
namespace ConformalQFT.Spacetime.Wick
open Complex.HadamardThreeLines
noncomputable section
set_option maxHeartbeats 1100000

abbrev Points (n : ℕ) := Fin n → TubePoint
def gaps (n : ℕ) := {z : Points n | ∀ i, z i ∈ upper}

lemma gaps_open (n : ℕ) : IsOpen (gaps n) := by
  simp only [gaps,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => upper_open.preimage (continuous_apply i)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {n : ℕ}
    {a B c : ℝ} {F : Points n → H}

private lemma on_strip (hF : AnalyticOnNhd ℂ F (gaps n)) (hB : 0 < B)
    (hb : ∀ z ∈ gaps n, ‖F z‖ ≤ B) (g : ℂ → Points n) (hg : Differentiable ℂ g)
    (hm : MapsTo g ClosedStrip (gaps n))
    (he : ∀ w : ℂ, w.re = 0 → ‖F (g w)‖ ≤ B * Real.exp (-a)) (hc : c ∈ Ioo (0:ℝ) 1) :
    ‖F (g c)‖ ≤ B * Real.exp (-(a*(1-c))) := by
  have h₀ : (c:ℂ) ∈ ClosedStrip := ⟨hc.1.le,hc.2.le⟩
  have hh : ∀ w ∈ ClosedStrip, DifferentiableAt ℂ (F ∘ g) w :=
    fun w hw => (hF _ (hm hw)).differentiableAt.comp w (hg w)
  have hs : closure OpenStrip ⊆ ClosedStrip := by
    refine closure_minimal (fun _ hw => ⟨hw.1.le,hw.2.le⟩) ?_
    exact isClosed_Icc.preimage Complex.continuous_re
  have hd : DiffContOnCl ℂ (F ∘ g) OpenStrip :=
    ⟨fun w hw => (hh w (hs (subset_closure hw))).differentiableWithinAt,
      fun w hw => (hh w (hs hw)).continuousAt.continuousWithinAt⟩
  have hm' : BddAbove ((norm ∘ (F ∘ g)) '' ClosedStrip) := by
    refine ⟨B,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hb _ (hm hw)
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (F ∘ g) h₀ hd hm' he
    (fun w hw => hb _ (hm (show w.re ∈ Icc 0 1 by rw [show w.re = 1 from hw];simp)))
  refine h.trans_eq ?_
  rw [Complex.ofReal_re,Real.mul_rpow hB.le (Real.exp_pos _).le,← Real.exp_mul,neg_mul,
    mul_right_comm,← Real.rpow_add hB,sub_add_cancel,Real.rpow_one]

lemma interpolate (hF : AnalyticOnNhd ℂ F (gaps n)) (hB : 0 < B)
    (hb : ∀ z ∈ gaps n, ‖F z‖ ≤ B)
    (he : ∀ z, (∀ i, WickGap (z i)) → ‖F z‖ ≤ B * Real.exp (-a))
    (hc : c ∈ Ioo (0:ℝ) 1) (z : Points n) (hz : ∀ i, Reach c (z i)) :
    ‖F z‖ ≤ B * Real.exp (-(a*(1-c)^2)) := by
  have h₁ (y : Points n) (hy : ∀ i, TimeReach c (y i)) :
      ‖F y‖ ≤ B * Real.exp (-(a*(1-c))) := by
    let g (w : ℂ) (i : Fin n) := timePath c (y i) w
    have hd : Differentiable ℂ g := differentiable_pi.mpr fun i => timePath_diff c (y i)
    have h := on_strip hF hB hb g hd (fun _ hw i => timePath_upper hc.1 (hy i) hw)
      (fun w hw => he _ (fun i => timePath_start hc.1 (hy i) hw)) hc
    rwa [show g c = y from funext fun _ => timePath_end hc.1 _] at h
  let g (w : ℂ) (i : Fin n) := spacePath c (z i) w
  have hd : Differentiable ℂ g := differentiable_pi.mpr fun i => spacePath_diff c (z i)
  have h := on_strip hF hB hb g hd (fun _ hw i => spacePath_upper hc.1 (hz i) hw)
    (fun w hw => h₁ _ (fun i => spacePath_start (hz i) hw)) hc
  rwa [show g c = z from funext fun _ => spacePath_end hc.1 _,mul_assoc a,← sq] at h

def inside (R : ℝ) (z : TubePoint) :=
  spatial z + 1/R < (z 0).im ∧ ‖z 0‖ < R

def fraction (R : ℝ) := 1-1/(4*R^2)

lemma fraction_mem {R : ℝ} (hR : 1 ≤ R) : fraction R ∈ Ioo (0:ℝ) 1 := by
  unfold fraction
  have hp : 0 < R := by linarith
  constructor
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith
  · exact sub_lt_self _ (by positivity)

lemma inside_reach {R : ℝ} (hR : 1 ≤ R) {z : TubePoint} (hz : inside R z) :
    Reach (fraction R) z := by
  have hp : 0 < R := by linarith
  have htime : 1/R < (z 0).im := by linarith [hz.1,spatial_nonneg z]
  have hpos := (one_div_pos.mpr hp).trans htime
  have hn := hz.2
  refine ⟨hpos,?_,?_⟩
  · let w := z 0 * -Complex.I
    have hw : w.re = (z 0).im := by simp [w]
    have hnorm : ‖w‖ = ‖z 0‖ := by simp [w]
    have h₁ : |w.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hw.symm ▸ hpos))
    have h₂ : Real.cos w.arg ≤ π/2-|w.arg| := by
      simpa only [Real.sin_pi_div_two_sub,Real.cos_abs] using Real.sin_le (sub_nonneg.mpr h₁.le)
    have h₃ : 1/R < R * (π/2-|w.arg|) := by
      rw [← hw,← Complex.norm_mul_cos_arg] at htime
      exact htime.trans_le (mul_le_mul (hnorm.trans_le hn.le) h₂
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp h₁)).le hp.le)
    change |w.arg| < (1-1/(4*R^2))*(π/2)
    field_simp at h₃ ⊢
    linarith only [h₃,Real.pi_lt_four]
  · have h₁ := (Complex.im_le_norm (z 0)).trans_lt hn
    have h₂ : 1/(4*R^2) * (z 0).im ≤ 1/R := by
      field_simp
      linarith
    unfold fraction
    linarith [hz.1]

end
end ConformalQFT.Spacetime.Wick
