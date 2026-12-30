import ConformalPhi4.Point.Displacement

/-! 闭块内裸场差的混合范数。空间 Lipschitz 性使用迹的弱导数，
两种场半径共享同一个线性差商估计。 -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 1000000

lemma diff_budget {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {F : Field σ hσ X →L[ℝ] ℂ} {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h)
    (hF : ∀ φ, ‖F φ‖ ≤ b * directionNorm σ hσ X φ) :
    Budget h 1 F (ENNReal.ofReal h * ENNReal.ofReal b) := by
  have hT : LinearBudget h F (ENNReal.ofReal h * ENNReal.ofReal b) := by
    intro v u _ hv
    rw [mul_left_comm,← ENNReal.ofReal_mul' hb,mul_comm u]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      ((hF v).trans (mul_le_mul_of_nonneg_left hv hb))) zero_le
  intro φ
  refine (hT.jet φ).trans ?_
  rw [size,pow_one,← mul_assoc,← ENNReal.ofReal_mul' hh.le,add_mul,
    div_mul_cancel₀ _ hh.ne',one_mul,ENNReal.ofReal_add (apply_nonneg _ _) hh.le,
    add_mul]
  refine add_le_add ((ENNReal.ofReal_le_ofReal (hF φ)).trans_eq ?_) le_rfl
  rw [ENNReal.ofReal_mul hb,mul_comm]

end
end ConformalPhi4.BMS.Projection

namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical FSp BMS.Projection BMS.Spatial BMS.Wick
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {i : ℕ} {y : Blk} {z w : R3}

private lemma bare_lip_local (F : Frame A g m C B) (i : ℕ) (hy : y.lev = 0)
    (hz : z.ofLp ∈ cube y.pos) (hw : w.ofLp ∈ cube y.pos) :
    let u := A.wickData g m i y z.ofLp .linear - A.wickData g m i y w.ofLp .linear
    fieldNorm A.S.rg.h P.κ (u {y}) ≤ ENNReal.ofReal (growth P.c P.G 1) * 2 *
      (ENNReal.ofReal A.S.rg.h * ENNReal.ofReal (3 * ‖z-w‖)) ∧
    zeroFieldNorm A.S.rg.t (u {y}) ≤
      (ENNReal.ofReal A.S.rg.t * ENNReal.ofReal (3 * ‖z-w‖)) * 2 := by
  let X := ({y} : Finset Blk)
  let x := anchor y
  have hX := single_poly P.L hy
  let T := A.trace_bound hX.2
  let Y := BMS.Field A.S.rg.σ A.S.rg.hσ X
  let L := Limit.pointLinear T x (zeroIndex 2) ⟨z.ofLp,hz⟩ -
    Limit.pointLinear T x (zeroIndex 2) ⟨w.ofLp,hw⟩
  let V := Limit.potentialAt A g m i X
  have he (φ : Y) : ‖L φ‖ ≤ 3 * ‖z-w‖ * directionNorm A.S.rg.σ A.S.rg.hσ X φ := by
    change ‖(Wick.evaluate x z.ofLp φ : ℂ) - (Wick.evaluate x w.ofLp φ : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_right_comm]
    have hn : ‖z.ofLp - w.ofLp‖ ≤ ‖z-w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => PiLp.norm_apply_le (z-w) j
    exact (value_lip φ x hz hw).trans (mul_le_mul_of_nonneg_left hn
      (mul_nonneg (by norm_num) (apply_nonneg _ _)))
  have hh : 0 < A.S.rg.h := mul_pos P.cp (Real.rpow_pos_of_pos A.S.pos _)
  have ht : 0 < A.S.rg.t := zero_lt_one.trans_le A.ref_one
  have hr : Regular (fun φ => L φ) :=
    (regular x hz .linear T 0).sub (regular x hw .linear T 0)
  have hV : Regular V := T.potential_regular MeasurableSet.univ _ _ _
  have hs := (A.local_est.stability _ _ hX.2 (blockRegion X) (region_meas _) (Set.Subset.refl _)
    _ _ (F.critical.couplings F.small.1.1 i)).1
  rw [potential_full] at hs
  intro u
  have hu : u X = fun φ => L φ * Complex.exp (-V φ) := by
    funext φ
    simp only [X,u,Pi.sub_apply,wickData,at_anchor,mark,← sub_mul]; rfl
  change fieldNorm _ _ (u X) ≤ _ ∧ zeroFieldNorm _ (u X) ≤ _
  rw [hu]
  have h₁ := diff_budget (by positivity) hh he
  have h₂ := diff_budget (by positivity) ht he
  have h8 : X.card ≤ 8 := by simp [X]
  have h₃ := fieldNorm_le_of_jet (power_stable_reg A.local_est P.κp.le A.S.pos hX h8
    P.cp (by decide : 1 ≤ 9) hr hV hs h₁)
  have h₄ := (fieldJet_mul_le hr hV.neg.exp ht.le 0).trans
    (mul_le_mul h₂.zero (star_stable hs 0) zero_le zero_le)
  simp only [card_singleton,pow_one] at h₃ h₄
  exact ⟨h₃,h₄⟩

def initialPrice (A : D.Dynamics P ε) :=
  max ((P.L:ℝ)^5 * (A.S.rg.t * 3 * 2))
    (ε^2 * ((P.L:ℝ)^5 * (growth P.c P.G 1 * 2 * (A.S.rg.h * 3))))

lemma initialPrice_nn (A : D.Dynamics P ε) : 0 ≤ initialPrice A :=
  le_max_of_le_left (by have ht := zero_lt_one.trans_le A.ref_one; positivity)

lemma Frame.bare_difference (F : Frame A g m C B) (hy : y.lev = 0)
    {u : A.V y} (hz : z.ofLp ∈ cube y.pos) (hw : w.ofLp ∈ cube y.pos)
    (hu : u.val = A.wickData g m i y z.ofLp .linear - A.wickData g m i y w.ofLp .linear) :
    A.combined u ≤ initialPrice A * ‖z-w‖ := by
  have hh : 0 < A.S.rg.h := Limit.h_positive A
  have ht : 0 < A.S.rg.t := zero_lt_one.trans_le A.ref_one
  have hg := growth_pos P.cp P.G 1
  have ho (X) (_ : IsPoly P.L 0 X) (hx : X ≠ {y}) : u.val X = fun _ => 0 := by
    rw [hu,Pi.sub_apply,wickData,wickData,off hx,off hx]
    funext φ; exact sub_self _
  have hc := single_cost (p := 0) (h := A.S.rg.h) (k := some P.κ) ho
  have ht' := single_cost (p := 0) (h := A.S.rg.t) (k := none) ho
  obtain ⟨he,hf⟩ := bare_lip_local F i hy hz hw
  rw [← hu] at he hf
  have hp : polymerWeight P.L 0 {y} = ENNReal.ofReal ((P.L:ℝ)^5) := by simp [polymerWeight]
  rw [hp] at hc ht'
  rw [initialPrice,max_mul_of_nonneg _ _ (norm_nonneg _),combined]
  apply max_le_max
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [Anchored.star_eq]
    refine ht'.trans ((mul_le_mul_of_nonneg_left hf zero_le).trans_eq ?_)
    rw [show (P.L:ℝ)^5 * (A.S.rg.t * 3 * 2) * ‖z-w‖ =
      (P.L:ℝ)^5 * (A.S.rg.t * (3 * ‖z-w‖) * 2) by ring]
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (P.L:ℝ)^5),ENNReal.ofReal_mul ht.le,
      ENNReal.ofReal_mul' zero_le_two,ENNReal.ofReal_ofNat]
  rw [mul_assoc (ε^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [Anchored.size_eq]
  refine hc.trans ((mul_le_mul_of_nonneg_left he zero_le).trans_eq ?_)
  rw [show (P.L:ℝ)^5 * (growth P.c P.G 1 * 2 * (A.S.rg.h * 3)) * ‖z-w‖ =
    (P.L:ℝ)^5 * (growth P.c P.G 1 * 2 * (A.S.rg.h * (3 * ‖z-w‖))) by ring]
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (P.L:ℝ)^5),ENNReal.ofReal_mul hh.le,
    ENNReal.ofReal_mul (mul_nonneg hg.le zero_le_two),ENNReal.ofReal_mul hg.le,
    ENNReal.ofReal_ofNat]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
