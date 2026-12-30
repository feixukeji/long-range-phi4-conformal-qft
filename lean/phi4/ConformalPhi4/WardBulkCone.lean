import ConformalPhi4.WardBulkVariation
import ConformalPhi4.Dichotomy

/-! The one-step cone bounds, including the physical nonmass drift. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.RG
noncomputable section
open Tiling Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {s : RG} {X : Finset Blk}
variable {u : s.Point} {x y : s.Tangent} {z t : ℂ} (hu : s.size u ≤ 1/4)
  (hx : z ∈ lineDisk (4*‖x‖)) (hy : t ∈ lineDisk (4*‖y‖))
variable {D K C : ℝ} {J : s.Shell} (B : s.Budget J.av D K C)
  (hs : Small s.L s.ε (max (4*K) C) C) (v : Variation J u K C)

def expansion (s : RG) := (s.L:ℝ)^(3/2:ℝ)/2

def massError (s : RG) (K C : ℝ) :=
  max (4*K) C * (s.L:ℝ)^(3/2:ℝ) * s.ε^(1/2+1/64:ℝ)

def nonmass (s : RG) (x : s.Tangent) := s.a * |x.2.1| + s.r * ‖x.2.2‖

def driftPrice (s : RG) (K : ℝ) := (4*K+1)*s.r

include B in
lemma expansion_big : 2 ≤ s.expansion := by
  have h : (s.L:ℝ) ≤ (s.L:ℝ)^(3/2:ℝ) := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le s.L1 (by norm_num))
  unfold expansion
  linarith only [h,B.large]

include B hs in
lemma expansion_gap : s.expansion + s.massError K C ≤ s.lam := by
  have h : (s.L:ℝ)^(3/2:ℝ) ≤ s.lam := Real.rpow_le_rpow_of_exponent_le s.L1
    (by linarith [s.pos])
  have hb := expansion_big B
  unfold expansion at hb ⊢
  linarith only [h,hb,show s.massError K C ≤ 1 from hs.s3]

namespace Variation

lemma rem_estimate (x : s.Tangent) :
    ‖(v.map x).2.2‖ ≤ 4*s.contraction*‖x‖ := by
  have hp := s.rp
  rw [v.formula]
  change ‖s.r⁻¹ • v.dR x‖ ≤ _
  erw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (mul_le_mul_of_nonneg_left (v.R_bound x) (by positivity : 0 ≤ s.r⁻¹)).trans_eq ?_
  unfold goalR; field_simp

include B in
theorem expand_mass (x : s.Tangent) :
    |(v.map x).1 - s.lam*x.1| ≤ s.massError K C * ‖x‖ := by
  rw [v.formula]
  change |s.lam*x.1 + v.dm x / s.b - s.lam*x.1| ≤ _
  rw [add_sub_cancel_left,abs_div,abs_of_pos s.bp,div_le_iff₀ s.bp]
  have he : s.massError K C * s.b =
      max (4*K) C * (s.L:ℝ)^(3/2:ℝ) * s.ε^(5/2:ℝ) := by
    unfold massError RG.b
    rw [mul_assoc,← Real.rpow_add s.pos]
    norm_num
  have h : C ≤ max (4*K) C * (s.L:ℝ)^(3/2:ℝ) :=
    (le_max_right _ _).trans (le_mul_of_one_le_right (B.Cnn.trans (le_max_right _ _))
      (Real.one_le_rpow s.L1 (by norm_num)))
  rw [mul_right_comm (s.massError K C),he]
  exact (v.m_bound x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg s.pos.le _)) (norm_nonneg _))

include B hs in
lemma quartic_estimate (x : s.Tangent) :
    s.a * |(v.map x).2.1| ≤ (2-s.q)*(s.a * |x.2.1|) + 4*K*s.r*‖x‖ := by
  have ht := ((J.autonomous_bounds B).bounds B.large hs).θ_nonneg
  have ha := s.ap
  rw [v.formula]
  change s.a * |(2-s.q)*x.2.1 + v.dg x / s.a| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le).trans ?_
  rw [mul_add,abs_mul,abs_of_nonneg (show 0 ≤ 2-s.q from ht),abs_div,abs_of_pos ha,
    mul_div_cancel₀ _ ha.ne',mul_left_comm]
  exact add_le_add le_rfl (v.g_bound _)

include B hs in
theorem contract (x : s.Tangent) :
    ‖(v.map x).2‖ ≤ (1-s.ε)*‖x‖ := by
  have h := (J.autonomous_bounds B).bounds B.large hs
  have he : s.a * (max (4*K) C * s.ε^(5/4-1/64:ℝ)) = max (4*K) C * s.r := by
    unfold RG.a RG.r
    rw [mul_left_comm,← Real.rpow_add s.pos]; norm_num
  rw [Prod.norm_def,Real.norm_eq_abs]
  refine max_le ((mul_le_mul_iff_right₀ s.ap).mp ?_) ((v.rem_estimate x).trans ?_)
  · have ht : |x.2.1| ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
    refine (quartic_estimate B hs v x).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h.num2 (norm_nonneg x)) s.ap.le))
    change _ ≤ s.a * (((2-s.q)+max (4*K) C * s.ε^(5/4-1/64:ℝ))*‖x‖)
    rw [add_mul,mul_add,← mul_assoc s.a (_ * _),he,mul_left_comm s.a (2-s.q)]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht s.ap.le) h.θ_nonneg)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) s.rp.le)
        (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right (by linarith only [hs.half,
    show s.contraction ≤ 1/16 from rpow_quarter B.large]) (norm_nonneg _)

include B hs in
theorem drift (x : s.Tangent) (hx : ‖x.2‖ ≤ |x.1|) :
    s.nonmass (v.map x) ≤ s.nonmass x + s.driftPrice K * |x.1| := by
  have he : ‖x‖ = |x.1| := by rw [Prod.norm_def,Real.norm_eq_abs,max_eq_left hx]
  have hq : 1 ≤ s.q := Real.one_le_rpow s.L1 s.pos.le
  have h := (norm_snd_le (v.map x).2).trans (contract B hs v x)
  have hn : ‖(v.map x).2.2‖ ≤ |x.1| :=
    h.trans ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.pos])).trans_eq he)
  have hg := quartic_estimate B hs v x
  rw [he] at hg
  unfold nonmass driftPrice
  linarith only [hg,mul_le_mul_of_nonneg_left hn s.rp.le,
    mul_le_mul_of_nonneg_right hq (mul_nonneg s.ap.le (abs_nonneg x.2.1)),
    mul_nonneg s.rp.le (norm_nonneg x.2.2)]

end Variation
end
end ConformalPhi4.BMS.RG
