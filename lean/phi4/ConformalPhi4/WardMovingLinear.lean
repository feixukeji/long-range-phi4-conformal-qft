import ConformalPhi4.WardMovingAtom

/-! Exact decomposition of the fourth row as a sum of marked
products. The distinguished block is the parent of the marked point. -/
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
open Volume Wick EndPoint
variable {X Y Z : Finset Blk} {K : Family A}
  (H : A.Critical g m) (hr : A.WickReady) (hu : UnitsSmall P ε)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (h₈ : X.card ≤ 8)
variable (hm : ModeReady P ε) (hy : y.lev = 0) (odd : Bool)
  {v : A.V y} (hv : RealData v.val)
open BMS.Reality (RealData)
open Initial
variable (E : Operators A g m C B k y)
  (hL : (4096:ℝ)^9 ≤ P.L)
open BMS.Spatial
variable {z : E3} (hz : z ∈ cube y.pos)

def movingCell (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) :=
  pointCell (parentMark P.L y) ((P.L:ℝ)⁻¹ • z) (A.preWeight g m k)

def movingRow (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.V y) (z : E3) :=
  ∑ X ∈ Flow.sm P.L y, (A.movingCoeff g m k true v X * Wick.rate P.L ε .linear) •
    BMS.Unit.pureWeight (A.movingCell g m k y z) (nextRegion P.L X)

include hv hx hX h₈ hz in
lemma reindexed_point (g m : ℝ) (k : ℕ) (hY : IsPoly P.L 0 Y)
    (he : cover P.L X = Y.image (blockAtLayer 1)) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Y) :
    let a := oddPolynomial P.L ε A.J.D.cov A.J.M.P (A.input g m k).g (A.input g m k).m
      y z hz false (A.representative v)
    removed P.odd ε A.J.D.cov (A.input g m k).g (A.input g m k).m a
      (Y.image (blockAtLayer 1)) X (layerFieldEquiv hY.2 1 φ) =
    (A.movingCoeff g m k true v X * Wick.rate P.L ε .linear) •
      (∏ b ∈ Y, BMS.Unit.cell (A.movingCell g m k y z) φ b) := by
  intro a
  have hb : parentMark P.L y ∈ Y := by
    rw [(next_iff hX hY).mpr he]; exact next_mem _ hx
  have ht : (P.L:ℝ)⁻¹ • z ∈ cube (parentMark P.L y).pos := shrink_cube P.odd y ⟨_,hz,rfl⟩
  have hu : ∀ x ∈ X, up (L := P.L) x ∈ Y.image (blockAtLayer 1) :=
    fun x hx => he ▸ mem_image_of_mem _ hx
  have hd : (A.movingCoeff g m k true v X:ℂ) =
      firstCoef (A.averageData v X) (A.fineV g m k X) := moving_real true hv g m k X
  have hV : evaluate (parent hu ⟨y,hx⟩) ((P.L:ℝ)⁻¹ • z) (layerFieldEquiv hY.2 1 φ) =
      evaluate ⟨parentMark P.L y,hb⟩ ((P.L:ℝ)⁻¹ • z) φ :=
    layerFieldEquiv_trace hY.2 1 φ (parent hu ⟨y,hx⟩) (zeroIndex 2) ht
  unfold a
  rw [monomial_piece hz P.odd ε A.J.D.cov A.J.M.P _ _ _ hx h₈ hu,hV,movingCell,
    pointCell_product _ ht hb,pre_product,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_mul,hd]
  have hpot : coarse P.L ε A.J.D.cov (A.input g m k).g (A.input g m k).m
        (layerFieldEquiv hY.2 1 φ) =
      potential Set.univ (A.preG g m k) (A.preM g m k) ((A.J.D.C:E3 → ℝ) 0) φ := by
    rw [coarse,layer_potential,← A.next]; rfl
  rw [hpot,Wick.rate,Power.degree,pow_one]
  unfold averageData fineV
  ring

include hy hv in
theorem moving_linear (g m : ℝ) (k : ℕ) :
    toFineLayer P.L (oddPart A g m k (A.representative v) y z hz false) = A.movingRow g m k v z := by
  funext Y φ
  rw [rename_apply,relabelRemainder,movingRow,Finset.sum_apply,Finset.sum_apply]
  by_cases hY : IsPoly P.L 0 Y
  · have hZ := isPoly_blockAtLayer (j := 1) P.odd.pos hY
    rw [dif_pos hY,oddPart,row,if_pos hZ,
      ← sum_filter_of_ne (p := fun X => X.card ≤ 8) (fun X _ h => by
        by_contra hn; exact h (by rw [removed,if_neg hn])),
      small_fibre P.odd hy hZ,sum_filter]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨hs,h₈,hx⟩ := small_legal (P := P) hy hX
    have hf := next_iff hs hY
    by_cases he : cover P.L X = Y.image (blockAtLayer 1)
    · rw [if_pos he,Pi.smul_apply,Pi.smul_apply,BMS.Unit.pureWeight,if_pos (hf.mpr he),← hf.mpr he]
      exact reindexed_point hs hx h₈ hv hz g m k hY he φ
    simp [he,BMS.Unit.pureWeight,mt hf.mp he]
  rw [dif_neg hY]
  symm
  refine sum_eq_zero fun X hX => ?_
  have hn : Y ≠ nextRegion P.L X := fun h => hY (h.symm ▸ next_poly (small_legal (P := P) hy hX).1)
  simp [BMS.Unit.pureWeight,hn]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
