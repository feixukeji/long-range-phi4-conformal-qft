import ConformalQFT.WightmanCutoff
import ConformalQFT.WightmanAngular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The energy inequality in a single spatial direction. The Euclidean
rotation of a shift through one unit of time is continued in the angle
after a spectral cutoff. Imaginary angles preserve the norm. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
open Wick
noncomputable section
set_option maxHeartbeats 1400000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : Set (Op H)} {D T : ℝ → bicomm s}

def bent (A B : bicomm s) (z : ℂ) := shiftedExp A B (Complex.cos z) (Complex.sin z)

lemma bent_analytic (A B : bicomm s) (z : ℂ) : AnalyticAt ℂ (bent A B) z := by
  have h : AnalyticAt ℂ (fun w => Complex.cos w • A + Complex.sin w • B) z :=
    (Complex.analyticAt_cos.smul analyticAt_const).add (Complex.analyticAt_sin.smul analyticAt_const)
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp h

private lemma bent_orbit (A B : bicomm s) (F : bicomm s) {f : ℂ → H} (hf : strip f) :
    strip (fun z => (F * bent A B z).val (f z)) := by
  obtain ⟨r,hr,hf⟩ := hf
  refine ⟨r,hr,DifferentiableOn.analyticOnNhd ?_ (band_open _)⟩
  intro z hz
  have hc := ((bicomm s).toSubalgebra.toSubmodule.subtypeL.differentiableAt (𝕜 := ℂ)).comp z
    (differentiableAt_const (c := F) |>.mul (bent_analytic A B z).differentiableAt)
  exact (hc.clm_apply (hf _ hz).differentiableAt).differentiableWithinAt

private lemma continue_shift (F A B : bicomm s)
    (hc : ∀ t ≥ (0:ℝ), ∀ x : ℝ, F * (D t * T x) = F * shiftedExp A B t x)
    {f g : ℂ → H} (hf : strip f) (hg : strip g)
    (he : ∀ᶠ t : ℝ in 𝓝 0, g t = (D (Real.cos t) * T (Real.sin t)).val (f t))
    (b : ℝ) : F.val (g (it b)) = (F * bent A B (it b)).val (f (it b)) := by
  have hh : strip (fun z => F.val (g z)) := by
    obtain ⟨r,hr,hg⟩ := hg
    exact ⟨r,hr,fun z hz => (F.val.analyticAt _).comp (hg z hz)⟩
  refine hh.eq (bent_orbit A B F hf) ?_ b
  filter_upwards [he,(Real.continuous_cos.tendsto 0).eventually
    (lt_mem_nhds (by simp : 0 < Real.cos 0))] with t ht ht'
  simp only [ht,bent,← Complex.ofReal_cos,← Complex.ofReal_sin,← hc _ ht'.le]
  rfl

private lemma energy_of_hyperbolic {E p : ℝ} (h : ∀ b, 0 ≤ Real.cosh b * E + Real.sinh b * p) :
    0 ≤ E+p := by
  have ht : Tendsto (fun b => Real.exp (-b)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hu := ((ht.pow 2).const_mul (E-p)).const_add (E+p)
  norm_num at hu
  refine ge_of_tendsto hu (Eventually.of_forall fun b => ?_)
  have he := mul_nonneg (Real.exp_pos (-b)).le (h b)
  rw [Real.cosh_eq,Real.sinh_eq] at he
  have h' : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linarith only [he,congrArg (· * (E+p)) h']

variable {ι : Type} {V : ι → H} {Y : ι → ℂ → H}

lemma energy_direction (hs : Abelian s) (hd : Heat D)
    (hv : Dense (Submodule.span ℂ (range V) : Set H))
    (ha : ∀ i, strip (Y i)) (hg : ∀ i j,
      ∀ᶠ t : ℝ in 𝓝 0, ⟪Y i t,Y j (-t)⟫_ℂ = ⟪V i,V j⟫_ℂ)
    (hg' : ∀ i j, ∀ᶠ t : ℝ in 𝓝 0, ⟪Y i t,V j⟫_ℂ = ⟪V i,Y j t⟫_ℂ)
    (hm : ι → ι) (hm' : ∀ i, V (hm i) = (D 1).val (V i))
    (he : ∀ i, ∀ᶠ t : ℝ in 𝓝 0, Y (hm i) t = (D (Real.cos t) * T (Real.sin t)).val (Y i t))
    {χ : Characters s} (hχ : χ ∈ regularHeat D) {p : Characters s → ℝ}
    (hχ' : LocalFrequency T p χ) :
    0 ≤ energy D χ + p χ := by
  obtain ⟨F,A,B,hF,h₁,hA,hB,hcut⟩ := cutoff hs hd hχ hχ'
  apply energy_of_hyperbolic
  intro b
  obtain ⟨U,hU⟩ := angular_unitary hv ha hg hg' b
  let Z := F * bent A B (it b)
  have heq : (F.val.comp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp (D 1).val)) =
      Z.val.comp U.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on hv ?_
    rintro _ ⟨i,rfl⟩
    change F.val (U ((D 1).val (V i))) = Z.val (U (V i))
    rw [← hm',hU,hU]
    exact continue_shift F A B hcut (ha i) (ha (hm i)) (he i) b
  have hn : ‖Z.val‖ ≤ 1 := by
    refine Z.val.opNorm_le_bound zero_le_one fun y => ?_
    obtain ⟨x,rfl⟩ := U.surjective y
    have h : F.val (U ((D 1).val x)) = Z.val (U x) := DFunLike.congr_fun heq x
    rw [← h,one_mul,U.norm_map]
    refine (F.val.le_opNorm _).trans ?_
    rw [U.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hF).trans
      (((D 1).val.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hd.2.2.2 _ one_pos.le).2))
  have hχZ := (eval_le χ Z).trans hn
  unfold Z bent it at hχZ
  rw [map_mul,h₁,one_mul,eval_shiftedExp,hA,hB,Complex.cos_mul_I,Complex.sin_mul_I,
    Complex.norm_exp,Real.exp_le_one_iff] at hχZ
  simp only [← Complex.ofReal_cosh,← Complex.ofReal_sinh,Complex.add_re,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im] at hχZ
  linarith only [hχZ]

end
end ConformalQFT.Spacetime.Spectral
