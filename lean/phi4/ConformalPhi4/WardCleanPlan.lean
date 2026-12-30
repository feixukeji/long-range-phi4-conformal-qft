import ConformalPhi4.WardSourceRemainder
import ConformalPhi4.WardInitialStep

/-! Choosing the common radius for the zero-field comparison at
the chosen shell. The positive extraction radius follows from B10. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 3000000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg
variable {S : SourcePlan P} (R : S.Ready D ε) (H : A.Critical g m)
  (T : StepLine A.J.M P.odd (A.input g m n) K k y)
  (hK : values K = A.bulkInput g m n)
  (hk : Input A (2*P.κ) B k) (hy : y ∈ B)


def CleanRadius (P : Plan N) (C cL er d ε : ℝ) :=
  3*C*P.A^2*ε ≤ 2*d*Real.log 2 ∧
  (0 < cL → 3*er*P.A^2*ε ≤ 2*d*cL)

lemma clean_eventually (P : Plan N) (C cL er : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), CleanRadius P C cL er d ε := by
  have h := eventually_power_le (3*C*P.A^2) (mul_pos (mul_pos two_pos hd)
    (Real.log_pos (by norm_num : (1:ℝ) < 2))) one_pos
  by_cases hc : 0 < cL
  · filter_upwards [h,eventually_power_le (3*er*P.A^2) (mul_pos (mul_pos two_pos hd) hc)
      one_pos] with ε h₁ h₂
    exact ⟨by simpa using h₁,fun _ => by simpa using h₂⟩
  filter_upwards [h] with ε h₁
  exact ⟨by simpa using h₁,fun h => False.elim (hc h)⟩

lemma CleanRadius.bounds {C cL er d : ℝ} (h : CleanRadius P C cL er d ε)
    (A : D.Dynamics P ε) (hC : 0 < C) (hr : 0 < er)
    (hR : er ≤ cL*((D.center P.L ε)^2)⁻¹) :
    3 * (C*(D.center P.L ε)^2) ≤ 2*(d*ε)*Real.log 2 ∧
      3*er ≤ 2*(d*ε)*(cL*((D.center P.L ε)^2)⁻¹) := by
  have hg := A.S.pos
  have hc : 0 < cL := pos_of_mul_pos_left (hr.trans_le hR) (by positivity)
  have he := A.S.small.range.1
  have h₀ := pow_le_pow_left₀ hg.le A.S.range.2 2
  rw [mul_pow] at h₀
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h.1 he.le,mul_le_mul_of_nonneg_left h₀ hC.le]
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (h.2 hc) he.le,mul_le_mul_of_nonneg_left h₀ hr.le]

namespace SourcePlan


def clean (S : SourcePlan P) (T : ℝ) :=
  Joint.cleanPrice P.L P.K₀ S.CL S.es S.er * factorCost N.K₁ T * S.stepRatio

lemma clean_pos (S : SourcePlan P) (T : ℝ) : 0 < S.clean T := by
  have := S.hp
  have := S.sp
  have := S.rp
  have := P.kp
  have := S.ratio_pos
  have := factorCost_pos N.K₁ T
  have := price_pos P.odd
  unfold clean Joint.cleanPrice StepLine.extractPrice; positivity

variable (hs : S.Small ε) (hL : CleanRadius P S.CL S.cL S.er S.stepRatio ε)
  {j : E3 → ℝ} {t : ℝ} (hj : Ward1.BC j) (ht : Volume.mass j ≤ t)

include R H hk hy hs hL hj ht in
theorem Ready.clean_source (n : ℕ) :
    ∃ K : Family A, values K = A.bulkInput g m n ∧
      star A 1 10 (oneMark A g m n j (values k) -
        Joint.naked P.odd ε A.J.D.cov A.J.M.P (A.input g m n) K k
          (Source.factor A.J.M.P (FluctuationLaw.smearSource j) 1)) ≤
      ENNReal.ofReal (S.clean t * ε) *
        (ENNReal.ofReal S.K₂ * mixedInput k P.L A.S.rg.h A.S.rg.t (2*P.κ)) := by
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,h₀,hS⟩ := R.orbit A
  obtain ⟨K,hK,⟨V⟩⟩ := R.line H hk hy n
  obtain ⟨hs₀,hf,hz⟩ := bulk_finite H R.small hK
  obtain ⟨h₁,h₂⟩ := R.gates H hK
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  let u := A.input g m n
  let r := Source.factor A.J.M.P (FluctuationLaw.smearSource j) 1
  have he : oneMark A g m n j (values k) = Joint.raw P.odd ε A.J.D.cov A.J.M.P u K k r := by
    have h := R.moving_corner H hK hk hy hk hj 0
    have hq : perturb K k 0 = K := by
      apply activities_ext; funext X φ; simp [perturb,Activity.add,Activity.smul]
    rw [hq] at h
    refine Eq.trans ?_ h
    unfold oneMark
    funext X φ; simp only [Pi.sub_apply,corner,zero_mul]
  have hr := factor_noise A.J.M hj ht
  have hc := (hS.extractionStability (1/64) u (by norm_num) (by norm_num) (H.adm n)).2.1
  obtain ⟨hc',hc''⟩ := hL.bounds A S.hp S.rp hc
  refine ⟨K,hK,?_⟩
  have he' : oneMark A g m n j (values k) = Joint.response V r := he.trans (Joint.raw_eq V r)
  rw [he',clean,mul_assoc (_ * _) S.stepRatio ε]
  exact Joint.source_remainder (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg A.radius_pos
    V (H.couplings R.small n) Q' hr A.S.pos hd A.double_scale hs₀ hk.2.1.1 (hk.off hy)
    hf hk.2.2.1 hz hk.2.2.2 S.large S.bp S.root h₀ hS P.κp.le (by norm_num : (0:ℝ) ≤ 1/64)
    (by norm_num) (H.adm n) P.kp S.hp S.sp S.rp S.budget h₁ h₂ (mul_pos S.ratio_pos A.S.small.range.1)
    hs.radius hc' hc'' (R.gate H hK)

end SourcePlan
end
end ConformalPhi4.Volume
