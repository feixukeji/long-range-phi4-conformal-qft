import ConformalPhi4.WardMovingPrice
import ConformalPhi4.WardInitialRegion

/-! Exact constant row on a moving anchor. There can be several
distinct small coarse covers, each with its own pure cell product. -/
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
variable (w : Family A)

lemma small_legal (hy : y.lev = 0) (h : X ∈ Flow.sm P.L y) :
    IsPoly P.L 0 X ∧ X.card ≤ 8 ∧ y ∈ X := by
  have ht := (mem_sm_iff P.odd.pos).mp h
  rwa [hy] at ht

lemma next_poly (hX : IsPoly P.L 0 X) : IsPoly P.L 0 (nextRegion P.L X) :=
  isPoly_blockAtLayer P.odd.pos (cover_poly P.odd hX)

lemma next_card (L : ℕ) (X : Finset Blk) : (nextRegion L X).card ≤ X.card :=
  card_image_le.trans card_image_le

lemma next_mem (L : ℕ) (h : y ∈ X) : parentMark L y ∈ nextRegion L X :=
  mem_image_of_mem _ (mem_image_of_mem _ h)

lemma next_iff (hX : IsPoly P.L 0 X) (hY : IsPoly P.L 0 Y) :
    Y = nextRegion P.L X ↔ cover P.L X = Y.image (blockAtLayer 1) := by
  constructor
  · rintro rfl
    exact (image_blockAtLayer_image (cover_poly P.odd hX).2 0).symm
  intro h
  rw [nextRegion,h,image_blockAtLayer_image hY.2]

lemma pre_product (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Y) :
    (∏ y ∈ Y, BMS.Unit.cell (A.preWeight g m k) φ y) =
      Complex.exp (-potential Set.univ (A.preG g m k) (A.preM g m k) ((A.J.D.C:E3 → ℝ) 0) φ) := by
  rw [← cells_product]
  refine prod_congr rfl fun y hy => ?_
  rw [BMS.Unit.cell,dif_pos hy,singleWeight,dif_pos hy]
  rfl

lemma reindexed_product (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ)
    (hY : IsPoly P.L 0 Y) (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Y) :
    Complex.exp (-constantTerm.coarsePotentialAll P.L ε A.J.D.cov (A.input g m k).g
      (A.input g m k).m (layerFieldEquiv hY.2 1 φ)) =
      ∏ y ∈ Y, BMS.Unit.cell (A.preWeight g m k) φ y := by
  rw [pre_product]
  have hh : constantTerm.coarsePotentialAll P.L ε A.J.D.cov (A.input g m k).g
      (A.input g m k).m (layerFieldEquiv hY.2 1 φ) =
      coarse P.L ε A.J.D.cov (A.input g m k).g (A.input g m k).m (layerFieldEquiv hY.2 1 φ) :=
    sum_cells _ _ _ _
  rw [hh,coarse,layer_potential,← A.next]; rfl

include hy in
lemma scalar_fibre (g m : ℝ) (k : ℕ) (v : A.V y) (hz : IsPoly P.L 1 Z) :
    (∑ X ∈ (kids P.L Z).powerset.filter (fun X => X.card ≤ 8 ∧ cover P.L X = Z),
      Volume.coefficient A g m k v.val X) =
    ∑ X ∈ (Flow.sm P.L y).filter (fun X => cover P.L X = Z),
      Volume.coefficient A g m k v.val X := by
  symm
  refine sum_subset ?_ ?_
  · intro X h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hh := small_legal (P := P) hy h₁
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hh.2.1,h₂⟩
    intro x hx
    exact (mem_kids P.odd (i := 0) hz.2).mpr (by rw [← h₂]; exact mem_image_of_mem _ hx)
  intro X hX hn
  obtain ⟨_,h8,he⟩ := mem_filter.mp hX
  have hz' : ∀ φ, v.val X φ = 0 := by
    by_cases hp : IsPoly P.L 0 X
    · exact (Anchored.spec v).anchor X (fun h => hn (mem_filter.mpr
        ⟨(mem_sm_iff P.odd.pos).mpr ⟨by rwa [hy],h8,h⟩,he⟩))
    exact (Anchored.spec v).support X hp
  simp only [Volume.coefficient,hz',integral_zero,zero_mul]

include hy hv in
theorem moving_scalar (g m : ℝ) (k : ℕ) :
    toFineLayer P.L (constantTerm A g m k v.val) =
      ∑ X ∈ Flow.sm P.L y, A.movingCoeff g m k false v X •
        BMS.Unit.pureWeight (A.preWeight g m k) (nextRegion P.L X) := by
  funext Y φ
  rw [rename_apply,relabelRemainder,Finset.sum_apply,Finset.sum_apply]
  by_cases hY : IsPoly P.L 0 Y
  · have hZ := isPoly_blockAtLayer (j := 1) P.odd.pos hY
    rw [dif_pos hY,constantTerm,if_pos hZ,scalar_fibre hy g m k v hZ,
      reindexed_product A g m k hY,sum_mul,sum_filter]
    refine sum_congr rfl fun X hX => ?_
    have hf := next_iff (small_legal (P := P) hy hX).1 hY
    have he : (A.movingCoeff g m k false v X : ℂ) = Volume.coefficient A g m k v.val X := by
      have h₁ := coefficient_match A g m k (A.representative v) X
      have h₂ : values (A.representative v) = v.val := rep_eq _
      rw [h₂] at h₁
      exact (moving_real false hv g m k X).trans h₁.symm
    simp only [Pi.smul_apply,Complex.real_smul,he,BMS.Unit.pureWeight,hf]
    split
    · rename_i h
      rw [← hf.mpr h]
    · simp
  rw [dif_neg hY]
  symm
  refine sum_eq_zero fun X hX => ?_
  have hn : Y ≠ nextRegion P.L X := fun h => hY (h.symm ▸ next_poly (small_legal (P := P) hy hX).1)
  simp [BMS.Unit.pureWeight,hn]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
