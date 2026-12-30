import ConformalPhi4.TheoremDReference

/-! §2.3. Use the same BMS estimates and budget at each scale.
The auxiliary normalized bump only indexes the parameter selection in Plan. -/

open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS

variable {D : DCutoff} {ρ : Mollifier R3}

/-- Uniform constants for the actual cutoff, with no normalization of its covariance. -/
structure Uniform (D : DCutoff) (N : NoiseBasis ρ) : Prop where
  data : ∀ L : ℕ, 1 ≤ L → ∀ ε ∈ Icc (0:ℝ) (1/5),
    ∃ C : CovarianceData N.K₁ 6 L ε,
      (C.Γ : E3 → ℝ) = (fun x => D.P (scalingDimension ε) (L:ℝ)⁻¹ 1 (euclid x)) ∧
      (C.C : E3 → ℝ) = (fun x => D.P (scalingDimension ε) 0 1 (euclid x)) ∧
      C.Cp = C.C ∧ Nonempty (FluctuationLaw C)
  ref : ∀ (L ε : ℝ), 1 ≤ L → 0 ≤ ε → ε ≤ 1 → ε * Real.log L ≤ 1 →
    Real.log L / N.Kr ≤ D.refA L ε ∧ D.refA L ε ≤ N.Kr * Real.log L

theorem uniform (hD : ∃ x, D.g x ≠ 0) : ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), D.Uniform N := by
  obtain ⟨K₁,h₁,hdata⟩ := D.autonomous_data 6
  obtain ⟨B,hB,hb⟩ := refA_bounds hD
  obtain ⟨K,hK⟩ := D.half_uok
  let m := ∫ x, D.g x
  have hm : 0 < m := positive_mass hD
  have hc : HasCompactSupport D.g := HasCompactSupport.intro (isCompact_closedBall 0 (1/2))
    fun x hx => D.support x (by simpa [Metric.mem_closedBall] using hx)
  let ρ₀ : Mollifier R3 := ⟨fun x => m⁻¹ * D.g x,contDiff_const.mul D.smooth,
    hc.mul_left,fun A x => congrArg (m⁻¹ * ·) (D.radial A x),by
      rw [integral_const_mul]; exact inv_mul_cancel₀ hm.ne'⟩
  have hr : Cs (m⁻¹ • D.bump) := HasCompactSupport.mul_left D.bump_compact
  have hg : 0 < ∫ x, (D.halfBump : E3 → ℝ) x := by
    simp only [halfBump,scl_apply,one_mul]
    rw [spatial_half,← int_R3]
    exact mul_pos (by norm_num) hm
  exact ⟨ρ₀,⟨1,K₁,B,m⁻¹ • D.bump,D.halfBump,1,1,K,one_pos,h₁,hB,hr,
    D.halfBump_compact,one_pos,le_rfl,hg,hK⟩,hdata,hb⟩

def center (D : DCutoff) (L ε : ℝ) :=
  (L^ε - 1)/(L^(2*ε) * D.refA L ε)

variable {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}

structure Scale (D : DCutoff) (P : Plan N) (ε : ℝ) : Prop where
  unif : D.Uniform N
  small : P.Small ε

namespace Scale
variable (S : D.Scale P ε)
include S

theorem estimates :
    N.lo * ε ≤ D.center P.L ε ∧ D.center P.L ε ≤ N.hi * ε ∧
    |D.refA P.L ε| ≤ N.Kr * Real.log P.L ∧
    (P.L:ℝ)^ε - 1 = ((P.L:ℝ)^ε)^2 * D.refA P.L ε * D.center P.L ε := by
  have hlp := zero_lt_one.trans P.L1
  have hq := Stage.qmax S.small
  have hlog : ε * Real.log P.L ≤ 1 := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hlp _) hq
    rw [Real.log_rpow hlp] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := S.unif.ref P.L ε P.L1.le S.small.range.1.le
    (S.small.range.2.trans (by norm_num)) hlog
  have hp := (div_pos (Real.log_pos P.L1) N.krp).trans_le h.1
  have hb := reference_coupling_bounds P.L1 S.small.range.1 N.krp h.1 h.2 hq
  refine ⟨?_,hb.2,by rw [abs_of_pos hp]; exact h.2,?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) S.small.range.1.le).trans ?_
    rw [div_mul_eq_mul_div,one_mul]
    exact hb.1
  · unfold center
    rw [mul_comm (2:ℝ) ε,Real.rpow_mul hlp.le,Real.rpow_two,
      mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos hlp _).ne') hp.ne')]

theorem pos : 0 < D.center P.L ε :=
  (mul_pos N.lo_pos S.small.range.1).trans_le S.estimates.1

def rg (S : D.Scale P ε) : RG :=
  ⟨6, by decide, P.L, P.odd, ε, S.small.range.1, D.center P.L ε, S.pos, N.K₁, P.K₀, P.CL,
    P.A, P.κ, P.κ', P.c, P.cL, P.es, P.er, 0, P.cw, P.wp⟩

theorem scales : S.rg.Scales N.lo N.hi P.cap :=
  ⟨N.lo_pos,S.estimates.1,S.estimates.2.1,S.small.range.2,P.large,Stage.qmax S.small,P.kp,P.Cp,N.kp,
    (mul_nonneg P.kp.le (Real.rpow_nonneg (Nat.cast_nonneg P.L) _)).trans (le_max_left _ _),
    P.kern,P.amp,P.lin,S.small.cost⟩

theorem budget : S.rg.Budget (D.refA P.L ε) P.cap P.K P.C :=
  S.scales.budget S.estimates.2.2.2
    (S.estimates.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))) (le_max_left _ _)

theorem range : D.center P.L ε ∈ Ioc 0 (P.A*ε) :=
  ⟨S.pos,S.estimates.2.1.trans (mul_le_mul_of_nonneg_right P.cover S.small.range.1.le)⟩

theorem shell :
    ∃ J : S.rg.Shell,
      (J.D.Γ : E3 → ℝ) = (fun x => D.P (scalingDimension ε) (P.L:ℝ)⁻¹ 1 (euclid x)) ∧
      (J.D.C : E3 → ℝ) = (fun x => D.P (scalingDimension ε) 0 1 (euclid x)) ∧
      J.D.Cp = J.D.C ∧ J.av = D.refA P.L ε := by
  obtain ⟨C,hΓ,hC,hCp,⟨M⟩⟩ := S.unif.data P.L P.odd.pos ε ⟨S.small.range.1.le,S.small.range.2⟩
  obtain ⟨hl,ht,_⟩ := P.est ε ⟨S.small.range.1,S.small.bms⟩ _ S.range C M
  obtain ⟨v,hv,hb⟩ := hl.vBound
  let J : S.rg.Shell := ⟨C,M,v,hv,hb.trans P.vbound,ht⟩
  refine ⟨J,hΓ,hC,hCp,?_⟩
  have he (x) : (C.C : E3 → ℝ) x =
      Cov141.PU ((3-ε)/2) (D.shell : E3 → ℝ) 0 1 x := by
    rw [hC,DCutoff.P,show 2*scalingDimension ε = (3-ε)/2 by unfold scalingDimension; ring]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [D.shell_eq,map_smul]
  change 36 * (∫ y : E3, ((P.L:ℝ)^(2*scalingDimension ε) *
    (C.C : E3 → ℝ) ((P.L:ℝ) • y))^2 - (C.Cp : E3 → ℝ) y ^ 2) = _
  rw [hCp,show 2*scalingDimension ε = (3-ε)/2 by unfold scalingDimension; ring]
  simp_rw [he]; rfl

end Scale
end
end ConformalPhi4.Flow.FC.DCutoff
