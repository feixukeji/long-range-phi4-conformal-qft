import ConformalPhi4.BMSOrbitQ

/-! 合并 B5 和轨道的余项盒，得到实际体流的全部估计。 -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS
open Flow Flow.FC Tiling Classical JetK
noncomputable section

private theorem bd_sum (P : CPar) {L j : ℕ} (hL : Odd L) (hσ : 2 ≤ P.σ)
    {X : Finset Blk} (hX : ∀ x ∈ X, x.lev = j)
    {Q R : Field P.σ hσ X → ℂ} (hQ : ContDiff ℝ 9 Q) (hR : ContDiff ℝ 9 R)
    {a : Sm → ℝ} (ha : Measurable a)
    (he : ∀ φ, (a φ : ℂ) = Q (restrictSmooth P.σ hσ X (lv P L j φ)) +
      R (restrictSmooth P.σ hσ X (lv P L j φ)))
    {b c B : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b+c ≤ B)
    (hq : fieldNorm P.h P.κ Q ≤ ENNReal.ofReal b)
    (hr : fieldNorm P.h P.κ R ≤ ENNReal.ofReal c) : (fld P L hL).Bd X a B := by
  refine ⟨⟨?_,ha,?_⟩,?_⟩
  · intro φ ψ h
    apply Complex.ofReal_injective
    rw [he, he, restrictSmooth_level_loc P hσ hX h]
  · intro φ T
    simp only [he,map_add]
    let S : (ℝ × ℝ) →L[ℝ] Field P.σ hσ X :=
      ((restrictSmooth P.σ hσ X).comp ((lv P L j).comp T)).toContinuousLinearMap
    exact ((hQ.add hR).comp (contDiff_const.add S.contDiff)).of_le (by decide)
  · intro φ f hf
    let p (t : ℝ) := restrictSmooth P.σ hσ X (lv P L j (φ + t • f))
    have hd : ∀ x ∈ X, C2 x.pos (lv P L j f) ≤ P.h := by
      intro x hx
      rw [← hX _ hx]
      exact local_direction P (L := L) (x := x) (hf x hx)
    have hp : ContDiff ℝ 9 p := by
      unfold p
      simp only [map_add,map_smul]
      fun_prop
    have hjet (K : Field P.σ hσ X → ℂ) (hk : ContDiff ℝ 9 K)
        (C : ℝ) (hC : 0 ≤ C) (hn : fieldNorm P.h P.κ K ≤ ENNReal.ofReal C) :
        JetK.J (fun t => K (p t)) 0 ≤ C * ∏ x ∈ X, (fld P L hL).G x φ := by
      have hj := jet_restrict hk (hpos P) (lv P L j φ) (lv P L j f) hd
      simp only [p,map_add,map_smul] at hj ⊢
      have hN := (fieldJet_le_fieldNorm_mul P.h P.κ K
        (restrictSmooth P.σ hσ X (lv P L j φ))).trans (mul_le_mul_of_nonneg_right hn zero_le)
      rw [largeReg_level P hL hσ hX,← ENNReal.ofReal_mul hC] at hN
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC ((fld P L hL).prod_G_nonneg X φ))).mp
        (hj.trans hN)
    simp only [he]
    have j₁ : D2at (fun t => Q (p t)) 0 := ((hQ.comp hp).of_le (by decide : (nj : WithTop ℕ∞) ≤ 9)).contDiffAt
    have j₂ : D2at (fun t => R (p t)) 0 := ((hR.comp hp).of_le (by decide : (nj : WithTop ℕ∞) ≤ 9)).contDiffAt
    refine (J_add_le j₁ j₂).trans ((add_le_add (hjet Q hQ b hb hq) (hjet R hR c hc hr)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hs ((fld P L hL).prod_G_nonneg X φ)

namespace Orbit
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ} (O : Orbit P e)

def qV (i : ℕ) (X : Finset Blk) (φ : Field O.S.rg.σ O.S.rg.hσ X) :=
  localQ P.L 0 (O.x i).g (O.D i).C (O.x i).w φ *
    Complex.exp (-potential Set.univ (O.x i).g (O.x i).m (O.ck i) φ)

theorem activity_cost :
    P.CL * O.S.gbar^(1/2:ℝ) + P.A * O.S.gbar^(3/4-ηB:ℝ) ≤ P.bulkCoeff * e^(1/2:ℝ) := by
  have he := O.S.sm.range.1
  have ht : e ≤ 1 := O.S.sm.range.2.trans (by norm_num)
  have hq := O.S.scales.upper_pow (by norm_num : (0:ℝ) ≤ 1/2)
  have hr := (O.S.scales.upper_pow (by norm_num [ηB] : (0:ℝ) ≤ 3/4-ηB)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he ht
      (by norm_num [ηB] : (1/2:ℝ) ≤ 3/4-ηB)) (Real.rpow_nonneg N.hi_pos.le _))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq P.Cp.le)
    (mul_le_mul_of_nonneg_left hr P.Ap.le)) ?_
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

set_option maxHeartbeats 1200000 in
theorem K_bound (he : P.A*e ≤ 1) (i : ℕ) (X : Finset Blk) (hX : IsPoly P.L i X) :
    O.fldO.Bd X (O.K X) (P.bulkCoeff * e^(1/2:ℝ)) := by
  let Y := X.image (blockAtLayer 0)
  let T := layerFieldEquiv (hσ := O.S.rg.hσ) hX.2 0
  have hy : IsPoly P.L 0 Y := isPoly_blockAtLayer P.odd.pos hX
  have hq : ContDiff ℝ 9 (O.qV i Y) := (O.Q_smooth i hy).mul
    (((O.traceBound hy.2).potential_smooth MeasurableSet.univ _ _ _).neg.cexp)
  have hr : ContDiff ℝ 9 ((O.x i).R Y) := (O.S.rg.rem_class (O.u i).2.2.1).smooth _ hy
  have ht : ContDiff ℝ 9 T := T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hm : Measurable (O.K X) := by
    have hfun : O.K X = O.kReal i Y ∘ O.scale i := funext (O.K_poly hX)
    rw [hfun]
    exact (O.measurable_K i Y).comp (scl_meas _ _)
  have hp := O.S.pos
  have hc := P.Cp
  have ha := P.Ap
  refine bd_sum O.S.par P.odd O.S.rg.hσ hX.2 (hq.comp ht) (hr.comp ht) hm ?_
    (by positivity) (by positivity) O.activity_cost ?_ ?_
  · intro φ
    rw [O.K_poly hX]
    have hreal : (O.kReal i Y (O.scale i φ) : ℂ) = O.kNorm i Y (O.scale i φ) := by
      rw [kReal, O.real_K, Complex.ofReal_re]
    exact hreal
  · have hb := ((O.local_est i).qBound 0 _ _ _ (O.coupling6 he i) (O.adm i).kernels).1
    erw [layerFieldEquiv_fieldNorm hX.2 0 _ _ hq]
    exact (le_polymerNorm P.odd.pos (by norm_num : (0:ℝ) ≤ 0) hy
      (fun W => fieldNorm O.S.rg.h P.κ (O.qV i W))).trans hb
  · erw [layerFieldEquiv_fieldNorm hX.2 0 _ _ hr]
    exact (le_polymerNorm P.odd.pos (by norm_num : (0:ℝ) ≤ 0) hy
      (fun W => fieldNorm O.S.rg.h P.κ ((O.x i).R W))).trans (O.adm i).activity

theorem est (he : P.A * e ≤ 1) :
    O.bulk.Est (P.bulkCoeff * e^(1/2:ℝ)) (P.bulkCoeff * e^(1/4:ℝ)) (P.radius e) :=
  ⟨O.B1,O.B3 he,O.B4,O.B11,O.B12,fun i X hX _ => O.K_bound he i X hX⟩

end Orbit
end
end ConformalPhi4.BMS
