import ConformalPhi4.WardBoundedTranslation
import ConformalPhi4.WardMobileOffset
import ConformalPhi4.WardModeCost

/-! Taylor cost for the actual initial displacement. Both constants
are uniform in the translation, the bare depth, and the trajectory. -/
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε R M : ℝ} {A : D.Dynamics P ε} {r n : ℕ} {f : Test}
open Volume FSp Tiling Finset
open scoped ENNReal
variable {x : R3} {X Y : Finset Blk} {u : Data A} {p : ℝ}

def jetRadius (D : DCutoff) (M : ℝ) := 1 + D.massD [] * M

lemma jetRadius_pos (D : DCutoff) (hM : 0 ≤ M) : 0 < jetRadius D M :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (D.massD_nonneg _) hM)

lemma offset_directions (A : D.Dynamics P ε) (hf : TestAt x R M f) (n : ℕ) (X : Finset Blk) :
    directionNorm A.S.rg.σ A.S.rg.hσ X
      (restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)) ≤ jetRadius D M := by
  have hp := (jetRadius_pos D hf.2.1).le
  apply directionNorm_restrict_le _ hp
  intro y _
  refine C2_le _ hp fun α hα z _ => ?_
  have h := hf.2.2 α (mem_mi.mpr (by omega))
  simp_rw [pa_wd] at h
  rw [pa_wd]
  exact (H_bound D (dim_lower A) P.L1.le (dim_upper A) n _ hf.2.1 h z).trans
    (le_add_of_nonneg_left zero_le_one)

lemma ref_le (A : D.Dynamics P ε) : A.S.rg.t ≤ (P.L:ℝ) := by
  change (P.L:ℝ)^((3+ε)/4) ≤ _
  exact (Real.rpow_le_rpow_of_exponent_le P.L1.le
    (by linarith [A.S.small.range.2] : (3+ε)/4 ≤ 1)).trans_eq (Real.rpow_one _)

def jetPrice (D : DCutoff) (P : Plan N) (M : ℝ) :=
  translationPrice P.L (jetRadius D M)

lemma jetPrice_pos (P : Plan N) (D : DCutoff) (hM : 0 ≤ M) : 0 < jetPrice D P M := by
  have := jetRadius_pos D hM
  have := zero_lt_one.trans P.L1
  unfold jetPrice translationPrice; positivity

variable (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hu : AtMark A 0 Y u) (h₁ : Volume.large A 0 0 P.κ u ≠ ⊤)
  (h₂ : Volume.star A 0 0 u ≠ ⊤)

include hf hr hu h₁ h₂ in
lemma translate_local (n : ℕ) (hX : IsPoly P.L 0 X) :
    zeroFieldNorm A.S.rg.t (translate A (offset A n f) u X) ≤
      ENNReal.ofReal (jetPrice D P M) * (zeroFieldNorm A.S.rg.t (u X) +
        ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ M r) *
          fieldNorm A.S.rg.h P.κ (u X)) := by
  let v := restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)
  let a := zeroFieldNorm A.S.rg.t (u X)
  let b := fieldNorm A.S.rg.h P.κ (u X)
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top h₂
    (le_polymerNorm P.odd.pos le_rfl hX (fun X => zeroFieldNorm A.S.rg.t (u X)))
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top h₁
    (le_polymerNorm P.odd.pos le_rfl hX (fun X => fieldNorm A.S.rg.h P.κ (u X)))
  have hv : largeReg P.κ v ≤ shiftCost D P.κ M r := by
    refine le_trans ?_ (TestAt.regulator A n hf hr hX.2)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P.κp] : P.κ ≤ 2*P.κ)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity))
  obtain ⟨J,hJ⟩ := hu.2.2 X
  have hz : zeroFieldNorm A.S.rg.t (translate A (offset A n f) u X) = fieldJet A.S.rg.t J v := by
    have heq : translate A (offset A n f) u X = (J.shift v).toFun := by
      funext ψ
      rw [translate,← hJ,add_comm]
      rfl
    rw [heq,zeroFieldNorm,fieldJet_shift,add_zero]
  have h₀ : zeroFieldNorm A.S.rg.t J ≤ ENNReal.ofReal a.toReal := by
    rw [hJ,ENNReal.ofReal_toReal ha]
  have hh : fieldNorm A.S.rg.h P.κ J ≤ ENNReal.ofReal b.toReal := by
    rw [hJ,ENNReal.ofReal_toReal hb]
  have hR := jetRadius_pos D hf.2.1
  have hL := zero_lt_one.trans P.L1
  have hq := Real.exp_pos (P.κ * gradientEnergy v)
  have hp : 0 < largeReg P.κ v := hq
  have hs : 0 < shiftCost D P.κ M r := hp.trans_le hv
  have ht := A.ref_one
  have hc := (show 0 ≤ P.starCost * ε^(9/4:ℝ) from
    (pow_nonneg (div_nonneg (zero_le_one.trans ht) A.radius_pos.le) _).trans A.S.ratio)
  rw [hz]
  refine (translated_jet J ht A.radius_pos P.κp.le hR (offset_directions A hf n X)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg h₀ hh).trans ?_
  have hprice : translationPrice A.S.rg.t (jetRadius D M) ≤ jetPrice D P M := by
    have := ref_le A
    unfold jetPrice translationPrice
    gcongr
  have hcost : (A.S.rg.t/A.S.rg.h)^9 * (b.toReal*largeReg P.κ v) ≤
      P.starCost * ε^(9/4:ℝ) * shiftCost D P.κ M r * b.toReal := by
    rw [mul_assoc (P.starCost * _),mul_comm (shiftCost _ _ _ _)]
    exact mul_le_mul A.S.ratio (mul_le_mul_of_nonneg_left hv ENNReal.toReal_nonneg)
      (by positivity) hc
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul hprice (add_le_add le_rfl hcost)
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (pow_nonneg
      (div_nonneg (zero_le_one.trans ht) A.radius_pos.le) _) (by positivity))) (jetPrice_pos P D hf.2.1).le)).trans_eq ?_
  rw [ENNReal.ofReal_mul (jetPrice_pos P D hf.2.1).le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal ha,
    ENNReal.ofReal_mul (mul_nonneg hc hs.le),ENNReal.ofReal_toReal hb]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
