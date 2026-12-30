import ConformalPhi4.Point.FullReg
import ConformalPhi4.Point.JetFourth

/-! 光滑确定性位移的全带单块零场喷射。将位移和零位移分别代入 B4，
相减消去同一 tilde 势。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open BMS Tiling Classical Volume EndPoint Dynamics.Frame
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B R M : ℝ} {A : D.Dynamics P ε} {l : Blk} {n r m : ℕ} {f : Test}

lemma fluct_all (A : D.Dynamics P ε) (hl : l.lev = 0) (hf : BoundedTest 1 M f)
    (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ)) (n : ℕ) :
    fluctReg P.κ (fluctuationStrength P.L ε P.κ')
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} (allShift A n m f)) ≤ fluctCap D P (bandMass P m M) r := by
  let z := restrictSmooth A.S.rg.σ A.S.rg.hσ {l} (allShift A n m f)
  have h₁ : largeReg P.κ z ≤ shiftCost D P.κ (bandMass P m M) r := by
    refine le_trans ?_ (full_reg hf hr A n (X := {l}) (by simpa [EndPoint.Level] using hl))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P.κp])
      (show 0 ≤ gradientEnergy z from
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
  have h₂ : massEnergy z ≤ (D.massD [] * bandMass P m M)^2 := by
    unfold z
    rw [massEnergy_restrictSmooth,sum_singleton]
    have he : pa 0 = (LinearMap.id : Module.End ℝ Sm) := LinearMap.ext pa_zero
    rw [← he]
    exact full_qI hf A n m l 0 (mem_mi.mpr (by simp))
  have h₃ : fluctuationStrength P.L ε P.κ' ≤ P.κ' :=
    mul_le_of_le_one_right P.κ'p.le (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le
      (by linarith [A.S.small.range.1]))
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (mul_le_mul h₃ h₂
    (sum_nonneg fun _ _ => sq_nonneg _) P.κ'p.le)) (Real.exp_pos _).le (Real.exp_pos _).le

def wholeCell (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (f : Test) (l : Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) :=
  A.physicalWeight g μ n l (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} (allShift A n m f) + φ)

theorem cell_whole (F : Frame A g μ C B) (hl : l.lev = 0)
    (hf : BoundedTest 1 M f) (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ)) (n : ℕ) :
    zeroFieldNorm A.S.rg.t (fun φ => wholeCell A g μ n m f l φ - A.physicalWeight g μ n l φ) ≤
      ENNReal.ofReal (cellPrice D P (bandMass P m M) r * ε) := by
  let X := ({l} : Finset Blk)
  let V := BMS.Field A.S.rg.σ A.S.rg.hσ X
  let z := restrictSmooth A.S.rg.σ A.S.rg.hσ X (allShift A n m f)
  let W := A.physicalWeight g μ n l
  let u := A.input g μ n
  let c := (A.J.D.C : E3 → ℝ) 0
  let t := (P.L:ℝ)^(-(3-ε)/2) * (A.J.D.Cp : E3 → ℝ) 0
  let G := localP (l := l) (hσ := A.S.rg.hσ) u.g u.m c t
  have hG : fluctNorm A.S.rg.t P.κ (fluctuationStrength P.L ε P.κ') G ≤
      ENNReal.ofReal (P.CL * D.center P.L ε) :=
    (A.local_est.pBound l _ _ (1/6) (by norm_num) le_rfl
      (F.critical.couplings F.small.1.1 n)).2
  have ht (a : V) : zeroFieldNorm A.S.rg.t (G a) ≤ ENNReal.ofReal (P.CL * D.center P.L ε) *
      ENNReal.ofReal (fluctReg P.κ (fluctuationStrength P.L ε P.κ') a) := by
    have hp : 0 < fluctReg P.κ (fluctuationStrength P.L ε P.κ') a :=
      by unfold fluctReg largeReg; positivity
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
      ((le_iSup (f := fun w => zeroFieldNorm A.S.rg.t (G w) /
        ENNReal.ofReal (fluctReg P.κ (fluctuationStrength P.L ε P.κ') w)) a).trans hG)
  have hX := Wick.single_poly P.L hl
  have hW : Regular W := (F.critical.physical_good F.small.1.1 n hX l (mem_singleton_self _)).1
  have hg (a : V) : Regular (G a) :=
    (hW.shift a).sub ((A.trace_bound hX.2).potential_regular MeasurableSet.univ u.g u.m t).neg.exp
  have he : (fun φ => wholeCell A g μ n m f l φ - W φ) = fun φ => G z φ - G 0 φ := by
    funext φ
    unfold G localP
    rw [zero_add,sub_sub_sub_cancel_right]
    rfl
  change zeroFieldNorm _ (fun φ => wholeCell A g μ n m f l φ - W φ) ≤ _
  rw [he]
  have hz : fluctReg P.κ (fluctuationStrength P.L ε P.κ') (0 : V) = 1 := by
    simp [fluctReg,Projection.zero_reg,massEnergy]
  refine (Joint.jet_sub (hg z) (hg 0) A.S.rg.t 0).trans ((add_le_add (ht z) (ht 0)).trans ?_)
  rw [hz,← mul_add]
  refine (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left A.S.range.2 P.Cp.le))
    (add_le_add (ENNReal.ofReal_le_ofReal (fluct_all A hl hf hr n)) le_rfl)
    zero_le zero_le).trans ?_
  rw [← ENNReal.ofReal_add (fluctCap_pos ..).le zero_le_one,← ENNReal.ofReal_mul'
    (add_nonneg (fluctCap_pos ..).le zero_le_one),cellPrice]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))


variable {X : Finset Blk} (F : Frame A g μ C B) (hX : IsPoly P.L 0 X)
    (hf : BoundedTest 1 M f) (hr : (P.L:ℝ)^m+2 ≤ (r:ℝ))

lemma whole_shift (A : D.Dynamics P ε) (g μ : ℝ) (n m : ℕ) (X : Finset Blk) (f : Test) :
    translate A (allShift A n m f) (baseUnit A g μ n X) =
      BMS.Unit.pureWeight (wholeCell A g μ n m f) X := by
  funext Y φ
  by_cases h : Y = X
  · subst Y
    simp only [translate,baseUnit,BMS.Unit.pureWeight,if_true]
    refine prod_congr rfl fun l hl => ?_
    rw [BMS.Unit.cell,BMS.Unit.cell,dif_pos hl,dif_pos hl,map_add,
      restrictField_restrictSmooth,add_comm]
    rfl
  simp [translate,baseUnit,BMS.Unit.pureWeight,h]

include F hX in
lemma whole_good (n m : ℕ) (f : Test) :
    BMS.Unit.Good X A.S.rg.h A.S.rg.t (wholeCell A g μ n m f) := by
  have hv := F.critical.physical_good F.small.1.1 n hX
  intro l hl
  refine ⟨Wick.shift_reg (hv l hl).1 _,fun φ => ?_⟩
  unfold wholeCell
  rw [Wick.shift_jet (hv l hl).1,Wick.shift_jet (hv l hl).1]
  exact (hv l hl).2 _

include F hX in

lemma whole_cost (n m : ℕ) (f : Test) :
    let v := translate A (allShift A n m f) (baseUnit A g μ n X) X
    AtZero A.S.rg.h (2^X.card) v ∧ AtZero A.S.rg.t (2^X.card) v := by
  have hw := whole_good F hX n m f
  have h (a : ℝ) (ha : 0 ≤ a) (he : a = A.S.rg.h ∨ a = A.S.rg.t) :
      AtZero a (2^X.card) (BMS.Unit.pureWeight (wholeCell A g μ n m f) X X) := by
    unfold BMS.Unit.pureWeight
    simp only [if_true]
    refine ⟨by positivity,Regular.prod X (fun l hl => hw.cell_regular hl X),?_⟩
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    exact hw.product_jet ha he subset_rfl _
  rw [whole_shift]
  exact ⟨h _ A.radius_pos.le (.inl rfl),h _ (zero_le_one.trans A.ref_one) (.inr rfl)⟩

def cellsPrice (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) (X : Finset Blk) :=
  (X.card:ℝ)*2^X.card*cellPrice D P M r

include F hX hf hr in
lemma whole_gap (n : ℕ) :
    let u := baseUnit A g μ n X
    AtZero A.S.rg.t (cellsPrice D P (bandMass P m M) r X * ε)
      (translate A (allShift A n m f) u X - u X) := by
  have hv := F.critical.physical_good F.small.1.1 n hX
  have hw := whole_good F hX n m f
  have hh := BMS.Unit.product_gap hw hv (zero_le_one.trans A.ref_one)
    (.inr rfl) (q := none) (by simp) (fun l hl => cell_whole F (hX.2 l hl) hf hr n)
  have he := A.S.small.range.1
  have hp := cellPrice_pos D P (bandMass P m M) r
  dsimp only
  rw [whole_shift]
  unfold baseUnit BMS.Unit.pureWeight
  simp only [if_true]
  refine ⟨by unfold cellsPrice; positivity,
    (Regular.prod X (fun l hl => hw.cell_regular hl X)).sub
      (Regular.prod X (fun l hl => hv.cell_regular hl X)),?_⟩
  rw [cellsPrice,mul_assoc _ (cellPrice ..),ENNReal.ofReal_mul (by positivity : 0 ≤ (X.card:ℝ)*2^X.card)]
  simpa [ENNReal.ofReal_mul] using! hh

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
