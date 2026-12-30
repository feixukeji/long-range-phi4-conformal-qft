import ConformalPhi4.BMSOrbitRegulator

/-! 抽取半径、分块的真空能和零场势。 -/
open Filter Topology Finset MeasureTheory
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Layers Classical
noncomputable section
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}

namespace Plan
variable (P : Plan N)

abbrev extCoeff := P.cL / N.hi
abbrev radius (e : ℝ) := P.extCoeff/e
abbrev bulkCoeff := max (P.CL * N.hi ^ (1/4:ℝ)) (P.CL * N.hi ^ (1/2:ℝ) + P.A * N.hi ^ (3/4-ηB:ℝ))

theorem ext_pos : 0 < P.extCoeff := div_pos P.clp N.hi_pos
theorem coeff_pos : 0 < P.coeff := by
  have := N.hi_pos
  have := N.kp
  unfold coeff
  positivity
theorem bulkCoeff_pos : 0 < P.bulkCoeff :=
  (mul_pos P.Cp (Real.rpow_pos_of_pos N.hi_pos _)).trans_le (le_max_left _ _)

theorem eventually_vacuum : ∀ᶠ e in 𝓝[>] 0, P.coeff * e ≤ Real.log 2 ∧ 2 < P.radius e := by
  have h : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hn : 0 < P.extCoeff / 2 := half_pos P.ext_pos
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hn),
    eventually_power_le P.coeff h (by norm_num : (0:ℝ)<1)] with e he hR ha
  refine ⟨by simpa using ha, (lt_div_iff₀ he).mpr ?_⟩
  change e < P.extCoeff / 2 at hR
  linarith
end Plan

namespace Orbit
variable (O : Orbit P e)

theorem extraction_stable (i : ℕ) :
    ExtractionStable P.L e (P.cL * O.S.gbar⁻¹) (O.D i) (O.x i).g (O.x i).m
      (stepF₀ P.L e (O.D i) (O.law i) (O.x i)) (stepF₁ P.L e (O.D i) (O.law i) (O.x i))
      (fun _ => fieldNorm O.S.rg.h P.κ) :=
  ((O.J i).H.extractionStability (1/64) (O.x i) (by norm_num) (by norm_num) (O.adm i)).2.2.1

theorem radius_le : P.radius e ≤ 2 * (P.cL * O.S.gbar⁻¹) := by
  have hg := O.S.pos
  have hc := P.clp
  rw [Plan.radius, Plan.extCoeff, div_div]
  exact le_trans (div_le_div_of_nonneg_left hc.le hg O.S.upper) (by rw [div_eq_mul_inv]; linarith [mul_pos hc (inv_pos.mpr hg)])

theorem B12 (l : Blk) : |O.bulk.E0 l| ≤ Real.log 2 := by
  by_cases h : l.lev = 0
  · change |∑ W ∈ sm P.L l, O.F0 W l| ≤ _
    simp only [F0,if_pos h, sum_const_zero,abs_zero]
    exact Real.log_nonneg (by norm_num)
  obtain ⟨i,l,rfl,hl⟩ : ∃ (i : ℕ) (a : Blk), l = liftB i a ∧ a.lev = 1 :=
    ⟨l.lev-1,blockAtLayer 1 l,Blk.ext (by change l.lev = l.lev-1+1; omega) rfl,rfl⟩
  have ht := (O.extraction_stable i l hl).1
  simp_rw [O.f0_eq i, ← Complex.ofReal_sum, Complex.norm_real,Real.norm_eq_abs] at ht
  rw [O.E0_lift i hl, FSp.E0, if_pos hl]
  exact ht

theorem Vt0 (h : P.coeff * e ≤ Real.log 2) (x : Blk) :
    |O.bulk.Vt x 0| ≤ Real.log 2 := by
  change |O.fineT x.lev x 0| ≤ _
  rw [fineT, O.loc_norm rfl, map_zero]
  simpa [wc] using (O.goodt x.lev).c0.trans h

theorem coupling6 (hsmall : P.A * e ≤ 1) (i : ℕ) : InCouplingRange P.A O.S.gbar (1/6) (O.x i).g (O.x i).m := by
  have h := (O.adm i).couplings
  have h₁ : O.S.gbar ≤ 1 := by
    have hq := O.S.coupling_range.2
    exact hq.trans hsmall
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge O.S.pos h₁ (by norm_num)) P.Ap.le)⟩

end Orbit
end
end ConformalPhi4.BMS
