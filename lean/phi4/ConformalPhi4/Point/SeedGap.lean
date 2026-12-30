import ConformalPhi4.Point.ShiftGap

/-! 从 B4 的单块估计推出平移单位的零场范数差。附着修正保持 ε² 阶。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open BMS Tiling Classical Volume EndPoint Dynamics.Frame FSp
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B R M : ℝ} {A : D.Dynamics P ε} {X : Finset Blk} {n r : ℕ} {f : Test}
  (F : Frame A g μ C B) (hX : IsPoly P.L 0 X)
  (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ))

lemma base_shift (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (X : Finset Blk) (f : Test) :
    translate A (offset A n f) (baseUnit A g μ n X) =
      BMS.Unit.pureWeight (windowCell A g μ n f) X := by
  funext Y φ
  by_cases h : Y = X
  · subst Y
    simp only [translate,baseUnit,BMS.Unit.pureWeight,if_true]
    refine prod_congr rfl fun l hl => ?_
    rw [BMS.Unit.cell,BMS.Unit.cell,dif_pos hl,dif_pos hl,map_add,
      restrictField_restrictSmooth,add_comm]
    rfl
  simp [translate,baseUnit,BMS.Unit.pureWeight,h]

def purePrice (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) (X : Finset Blk) :=
  boxPower P X * ((X.card:ℝ)*2^X.card*cellPrice D P M r)

lemma pure_nn (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) (X : Finset Blk) :
    0 ≤ purePrice D P M r X := by
  have := boxPower_pos P X
  have := cellPrice_pos D P M r
  unfold purePrice; positivity

include F hX hf hr in
theorem pure_change (n : ℕ) :
    let u := baseUnit A g μ n X
    Volume.star A 0 0 (translate A (offset A n f) u - u) ≤
      ENNReal.ofReal (purePrice D P M r X * ε) := by
  dsimp only
  rw [base_shift]
  have hv := F.critical.physical_good F.small.1.1 n hX
  have hw : BMS.Unit.Good X A.S.rg.h A.S.rg.t (windowCell A g μ n f) := by
    intro l hl
    refine ⟨Wick.shift_reg (hv l hl).1 _,fun φ => ?_⟩
    unfold windowCell
    rw [Wick.shift_jet (hv l hl).1,Wick.shift_jet (hv l hl).1]
    exact (hv l hl).2 _
  refine (BMS.Unit.pure_gap_cost (L := P.L) hw hv (zero_le_one.trans A.ref_one)
    (.inr rfl) (q := none) (by simp) (fun l hl => cell_change F (hX.2 l hl) hf hr n)).trans_eq ?_
  have hp := boxPower_pos P X
  have hc := cellPrice_pos D P M r
  rw [boxPower_eq,purePrice,mul_assoc (boxPower P X),mul_assoc _ (cellPrice D P M r),
    ENNReal.ofReal_mul hp.le,ENNReal.ofReal_mul (by positivity : 0 ≤ (X.card:ℝ)*2^X.card)]
  simp [ENNReal.ofReal_mul]

def editPrice (P : Plan N) (X : Finset Blk) :=
  ((P.CL+P.A)*P.A^2)*fillPrice P X

lemma edit_pos (P : Plan N) (X : Finset Blk) : 0 < editPrice P X := by
  have := P.Ap
  have := P.Cp
  have := fill_pos P X
  unfold editPrice; positivity

include F hX in
theorem correction_cost (n : ℕ) :
    let w := unitMark A g μ n X - baseUnit A g μ n X
    large A 0 0 P.κ w ≤ ENNReal.ofReal (fillPrice P X) ∧
      Volume.star A 0 0 w ≤ ENNReal.ofReal (editPrice P X * ε^2) := by
  have H := F.critical
  obtain ⟨k,hk⟩ := H.represents n
  have hv := H.physical_good F.small.1.1 n hX
  have hk' : SupportedOnPolymers P.L 0 (fun X => k X) := by
    rw [hk]; exact stepInputK_supported _ (H.adm n).support
  have hu := H.unit_rates F.small.1.1 n
  rw [← hk] at hu
  have hε := A.S.small.range.1
  have := P.Ap
  have := P.Cp
  have hf : 0 < unitField P ε := by unfold unitField; positivity
  have hs : 0 < unitStar P ε := by unfold unitStar; positivity
  have hf' : unitField P ε ≤ 1 := by linarith [F.units.1]
  have hs' : unitStar P ε ≤ 1 := by linarith [F.units.2]
  rw [unit_eq (K := k) hk,baseUnit,BMS.Unit.mark,add_sub_cancel_left]
  constructor
  · refine (Fill.correction_any hv P.odd hk' hX A.radius_pos.le (.inl rfl)
      (q := some P.κ) (by simpa using P.κp.le) hf hf' hu.1).trans ?_
    exact mul_le_of_le_one_left zero_le (by simpa using ENNReal.ofReal_le_ofReal hf')
  refine (Fill.correction_any hv P.odd hk' hX (zero_le_one.trans A.ref_one) (.inr rfl)
    (q := none) (by simp) hs hs' hu.2).trans_eq ?_
  rw [← ENNReal.ofReal_mul hs.le,unitStar,editPrice,mul_right_comm]
  rfl


lemma star_difference {v w : Data A} (hv : AtMark A 0 X v) (hw : AtMark A 0 X w) :
    Volume.star A 0 0 (v-w) ≤ Volume.star A 0 0 v + Volume.star A 0 0 w := by
  unfold Volume.star globalZeroNorm
  refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
  exact fun Y _ => Joint.jet_sub (hv.2.2 Y) (hw.2.2 Y) _ _

def movedPrice (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) (X : Finset Blk) :=
  jetPrice D P M * (editPrice P X +
    P.starCost * shiftCost D P.κ M r * fillPrice P X)

lemma moved_pos (D : DCutoff) (P : Plan N) (hM : 0 ≤ M) (r : ℕ) (X : Finset Blk) :
    0 < movedPrice D P M r X := by
  have := starCost_nn P
  have := edit_pos P X
  have := jetPrice_pos P D hM
  have := fill_pos P X
  have : 0 < shiftCost D P.κ M r := Real.exp_pos _
  unfold movedPrice; positivity

include F hX hf hr in
theorem correction_moved (n : ℕ) :
    let w := unitMark A g μ n X - baseUnit A g μ n X
    Volume.star A 0 0 (translate A (offset A n f) w) ≤
      ENNReal.ofReal (movedPrice D P M r X * ε^2) := by
  obtain ⟨h₁,h₂⟩ := correction_cost F hX n
  have hw := (strip_unit (F := F) hX n).error.mark
  have ht : TestAt 0 R M f := hf
  have hs := translate_star ht hr hw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂) n 0
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have he : ε^(9/4:ℝ) ≤ ε^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num)
  have h₃ := starCost_nn P
  have h₄ : 0 < shiftCost D P.κ M r := Real.exp_pos _
  have h₅ := edit_pos P X
  have h₆ := fill_pos P X
  refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add h₂
    (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he h₃) h₄.le)) h₁ zero_le zero_le)) zero_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (jetPrice_pos P D hf.2.1).le]
  unfold movedPrice
  congr 1
  ring

def shiftGap (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) (X : Finset Blk) :=
  movedPrice D P M r X + (editPrice P X + purePrice D P M r X)

lemma shiftGap_nn (D : DCutoff) (P : Plan N) (hM : 0 ≤ M) (r : ℕ) (X : Finset Blk) :
    0 ≤ shiftGap D P M r X :=
  add_nonneg (moved_pos D P hM r X).le (add_nonneg (edit_pos P X).le (pure_nn ..))

include F hX hf hr in
theorem unit_change (n : ℕ) :
    let u := unitMark A g μ n X
    Volume.star A 0 0 (translate A (offset A n f) u - u) ≤
      ENNReal.ofReal (shiftGap D P M r X * ε) := by
  intro u
  let v := baseUnit A g μ n X
  let T := translate A (offset A n f)
  have hu := strip_unit (F := F) hX n
  have hw : AtMark A 0 X (u-v) := hu.error.mark
  have hv : AtMark A 0 X v := by
    have h := mark_sub hu.full.mark hw
    change AtMark A 0 X (u-(u-v)) at h
    rwa [sub_sub_cancel] at h
  have he : T u - u = T (u-v) - ((u-v) - (T v - v)) := by
    rw [show T (u-v) = T u - T v from rfl]
    abel
  have h := star_difference (shift_support hw (offset A n f))
    (mark_sub hw (mark_sub (shift_support hv (offset A n f)) hv))
  have ha := star_difference hw (mark_sub (shift_support hv (offset A n f)) hv)
  have hp := A.S.small.range.1
  have hs : ε^2 ≤ ε := by nlinarith [A.S.small.range.2]
  have h₁ := moved_pos D P hf.2.1 r X
  have h₂ := edit_pos P X
  have h₃ := pure_nn D P M r X
  change Volume.star A 0 0 (T u-u) ≤ _
  rw [he]
  refine h.trans ((add_le_add (correction_moved F hX hf hr n)
    (ha.trans (add_le_add (correction_cost F hX n).2 (pure_change F hX hf hr n)))).trans ?_)
  rw [shiftGap,add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs h₁.le))
    (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs h₂.le)) le_rfl)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
