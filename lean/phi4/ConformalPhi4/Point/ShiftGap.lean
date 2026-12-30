import ConformalPhi4.TheoremDWard

/-! 光滑确定性位移的单块零场喷射。将位移和零位移分别代入 B4，
相减消去同一 tilde 势。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B R M : ℝ} {A : D.Dynamics P ε} {l : Blk} {n r : ℕ} {f : Test}

def fluctCap (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) :=
  shiftCost D P.κ M r * Real.exp (P.κ' * (D.massD [] * M)^2)

lemma fluctCap_pos (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) :
    0 < fluctCap D P M r := mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma fluct_offset (A : D.Dynamics P ε) (hl : l.lev = 0) (hf : BoundedTest R M f)
    (hr : R+2 ≤ (r:ℝ)) (n : ℕ) :
    fluctReg P.κ (fluctuationStrength P.L ε P.κ')
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} (offset A n f)) ≤ fluctCap D P M r := by
  let z := restrictSmooth A.S.rg.σ A.S.rg.hσ {l} (offset A n f)
  have h₁ : largeReg P.κ z ≤ shiftCost D P.κ M r := by
    refine le_trans ?_ (offset_reg A n hf hr (X := {l}) (by simpa [EndPoint.Level] using hl))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [P.κp])
      (show 0 ≤ gradientEnergy z from
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))
  have h₂ : massEnergy z ≤ (D.massD [] * M)^2 := by
    unfold z
    rw [massEnergy_restrictSmooth,sum_singleton]
    have he : pa 0 = (LinearMap.id : Module.End ℝ Sm) := LinearMap.ext pa_zero
    rw [← he]
    exact offset_qI A n hf l 0 (mem_mi.mpr (by simp))
  have h₃ : fluctuationStrength P.L ε P.κ' ≤ P.κ' :=
    mul_le_of_le_one_right P.κ'p.le (Real.rpow_le_one_of_one_le_of_nonpos P.L1.le
      (by linarith [A.S.small.range.1]))
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr (mul_le_mul h₃ h₂
    (sum_nonneg fun _ _ => sq_nonneg _) P.κ'p.le)) (Real.exp_pos _).le (Real.exp_pos _).le

def windowCell (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (f : Test) (l : Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) :=
  A.physicalWeight g μ n l (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} (offset A n f) + φ)

def cellPrice (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) :=
  P.CL * P.A * (fluctCap D P M r + 1)

lemma cellPrice_pos (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) :
    0 < cellPrice D P M r :=
  mul_pos (mul_pos P.Cp P.Ap) (add_pos (fluctCap_pos ..) one_pos)

theorem cell_change (F : Frame A g μ C B) (hl : l.lev = 0)
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (n : ℕ) :
    zeroFieldNorm A.S.rg.t (fun φ => windowCell A g μ n f l φ - A.physicalWeight g μ n l φ) ≤
      ENNReal.ofReal (cellPrice D P M r * ε) := by
  let X := ({l} : Finset Blk)
  let V := BMS.Field A.S.rg.σ A.S.rg.hσ X
  let z := restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)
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
  have he : (fun φ => windowCell A g μ n f l φ - W φ) = fun φ => G z φ - G 0 φ := by
    funext φ
    unfold G localP
    rw [zero_add,sub_sub_sub_cancel_right]
    rfl
  change zeroFieldNorm _ (fun φ => windowCell A g μ n f l φ - W φ) ≤ _
  rw [he]
  have hz : fluctReg P.κ (fluctuationStrength P.L ε P.κ') (0 : V) = 1 := by
    simp [fluctReg,Projection.zero_reg,massEnergy]
  refine (Joint.jet_sub (hg z) (hg 0) A.S.rg.t 0).trans ((add_le_add (ht z) (ht 0)).trans ?_)
  rw [hz,← mul_add]
  refine (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left A.S.range.2 P.Cp.le))
    (add_le_add (ENNReal.ofReal_le_ofReal (fluct_offset A hl hf hr n)) le_rfl)
    zero_le zero_le).trans ?_
  rw [← ENNReal.ofReal_add (fluctCap_pos ..).le zero_le_one,← ENNReal.ofReal_mul'
    (add_nonneg (fluctCap_pos ..).le zero_le_one),cellPrice]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
