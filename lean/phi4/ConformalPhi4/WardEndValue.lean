import ConformalPhi4.WardTransportMain
import ConformalPhi4.WardLayerLimit

/-! Terminal evaluation on the real source layer, for the hole ratios
of the autonomous trajectory. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate

def EndBound (w : Finset Blk → ℂ) := ∀ X, (∀ x ∈ X, x.lev = 0) → ‖w X‖ ≤ 2^X.card

def terminalSum (w : Finset Blk → ℂ) (a : Volume.Data A) := ∑' X, a X 0 * w X

variable {w : Finset Blk → ℂ} (hw : EndBound w)

include hw in
theorem terminal_bound (v : A.RealV) :
    Summable (fun X => v.val.val X 0 * w X) ∧
      ‖terminalSum (A := A) w v.val.val‖ ≤ Anchored.starNorm v.val := by
  let f := fun X => (v.val.val X 0).re
  have h := Anchored.spec v.val
  have hv : RealData v.val.val := v.property
  have he (X) : (f X:ℂ) = v.val.val X 0 := Complex.conj_eq_iff_re.mp (hv X 0)
  have hn (X) (hX : f X ≠ 0) : IsPoly P.L 0 X ∧ Δ₀ ∈ X := by
    constructor
    · by_contra hx
      exact hX (by simp [f,h.support X hx])
    · by_contra hx
      exact hX (by simp [f,h.anchor X hx])
  have hl : 2 ≤ (P.L:ℝ)^5 := (by norm_num : (2:ℝ) ≤ 65536^5).trans
    (pow_le_pow_left₀ (by norm_num) P.large _)
  obtain ⟨hs,ht⟩ := sum_controlled_by_star (x := Δ₀) rfl hl hn (fun X _ => he X)
    (apply_nonneg Anchored.starNorm v.val) (Anchored.star_eq v.val).symm.le
  have hb (X) : ‖v.val.val X 0 * w X‖ ≤ 2^X.card * |f X| := by
    rw [norm_mul,← he,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    by_cases hX : f X = 0
    · simp [hX]
    exact mul_le_mul_of_nonneg_right (hw X (hn X hX).1.2) (abs_nonneg _)
  have ha := Summable.of_norm_bounded hs hb
  exact ⟨ha,(norm_tsum_le_tsum_norm ha.norm).trans ((ha.norm.tsum_le_tsum hb hs).trans ht)⟩

def terminalMap (A : D.Dynamics P ε) {w : Finset Blk → ℂ} (hw : EndBound w) :
    A.RealV →ₗ[ℝ] ℝ where
  toFun v := (terminalSum (A := A) w v.val.val).re
  map_add' v u := by
    simp only [terminalSum,Submodule.coe_add,Pi.add_apply,add_mul]
    rw [Summable.tsum_add (terminal_bound hw v).1 (terminal_bound hw u).1,Complex.add_re]
  map_smul' a v := by
    simp only [terminalSum,Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,
      RingHom.id_apply,smul_eq_mul,mul_assoc]
    rw [tsum_mul_left,Complex.re_ofReal_mul]

include hw in
lemma terminal_even (v : A.RealV) : terminalMap A hw (A.realEven v) = terminalMap A hw v := by
  have he (X) : (A.realEven v).val.val X 0 = v.val.val X 0 := by
    rw [realEven_apply,Volume.NoiseMap.even_value,neg_zero]
    ring
  change (terminalSum (A := A) w (A.realEven v).val.val).re = (terminalSum (A := A) w v.val.val).re
  simp only [terminalSum,he]

include hw in
lemma terminal_star (v : A.RealV) : |terminalMap A hw v| ≤ Frame.realStar A v :=
  (Complex.abs_re_le_norm _).trans (terminal_bound hw v).2

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
