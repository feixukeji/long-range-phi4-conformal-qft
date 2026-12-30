import ConformalPhi4.WardPointChange
import ConformalPhi4.WardPointContact

/-! Ordinary and marked products on the same small set, as
vectors of the anchored real-linear space. -/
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
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

include hx hX hz in
lemma point_vector (A : D.Dynamics P ε) (h₈ : X.card ≤ 8) (a b : ℂ)
    (hs : StablePotential A.S.rg.h A.S.rg.t (D.center P.L ε) (blockRegion X)
      (potential (X := X) (hσ := A.S.rg.hσ) Set.univ a b ((A.J.D.C:E3 → ℝ) 0))) :
    let W := fun l (φ : BMS.Field A.S.rg.σ A.S.rg.hσ {l}) =>
      Complex.exp (-potential Set.univ a b ((A.J.D.C:E3 → ℝ) 0) φ)
    ∃ v : A.V y, v.val = BMS.Unit.pureWeight (pointCell y z W) X := by
  intro W
  let x : X := ⟨y,hx⟩
  let T := A.trace_bound hX.2
  let f := BMS.Unit.pureWeight (pointCell y z W) X
  have he : f X = Wick.mark x z .linear a b ((A.J.D.C:E3 → ℝ) 0) := by
    funext φ
    unfold f
    rw [BMS.Unit.pureWeight,if_pos rfl,pointCell_product _ hz hx]
    have hV : (∏ l ∈ X, BMS.Unit.cell W φ l) =
        Complex.exp (-potential Set.univ a b ((A.J.D.C:E3 → ℝ) 0) φ) := by
      rw [← cells_product]
      refine prod_congr rfl fun i hi => ?_
      rw [BMS.Unit.cell,dif_pos hi,singleWeight,dif_pos hi]
    rw [hV]; rfl
  have ho (Y : Finset Blk) (hY : Y ≠ X) : f Y = fun _ => 0 := funext fun _ => if_neg hY
  have hv := T.potential_regular MeasurableSet.univ a b ((A.J.D.C:E3 → ℝ) 0)
  obtain ⟨hf,ht⟩ := norm_weight x hz .linear T A.local_est P.κp.le A.S.pos P.cp
    P.odd.pos hX h₈ hv hs ((A.J.D.C:E3 → ℝ) 0)
  have hf' : fieldNorm A.S.rg.h P.κ (f X) ≠ ⊤ := by
    rw [he]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (Power.cost_fin _ _ _)) hf
  have ht' : zeroFieldNorm A.S.rg.t (f X) ≠ ⊤ := by
    rw [he]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (Power.cost_fin _ _ _) (by finiteness)) ht
  have hw₀ : polymerWeight P.L 0 X ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha : Anchored P.L A.S.rg.h A.S.rg.t P.κ y f := by
    refine ⟨fun Y hn => fun φ => ?_,fun Y hn => fun φ => ?_,fun Y => ?_,
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hw₀ hf')
        (BMS.Unit.one_polymer (r := A.S.rg.h) (q := some P.κ) (fun Y _ => ho Y)),
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hw₀ ht')
        (BMS.Unit.one_polymer (r := A.S.rg.t) (q := none) (fun Y _ => ho Y))⟩
    · rw [ho Y (fun h => hn (h.symm ▸ hX))]
    · rw [ho Y (fun h => hn (h.symm ▸ hx))]
    · by_cases hY : Y = X
      · subst Y; rw [he]; exact mark_regular x hz .linear T _ _ _
      rw [ho _ hY]; exact Regular.const _
  exact ⟨⟨f,ha⟩,rfl⟩

include H hr hX hx h₈ hz in
theorem Critical.both_points (k : ℕ) :
    ∃ u v : A.V y, u.val = A.markedPure g m (k+1) y z X ∧
      v.val = A.markedPre g m k y z X := by
  have h₁ := (A.local_est.stability X 0 hX.2 (blockRegion X) (region_meas _)
    (Set.Subset.refl _) _ _ (H.couplings hr.2.2 (k+1))).1
  have h₂ := (A.local_est.stability X 0 hX.2 (blockRegion X) (region_meas _)
    (Set.Subset.refl _) _ _ (H.couplings hr.2.2 k)).2.2
  rw [potential_full] at h₁
  rw [potential_full,A.next] at h₂
  obtain ⟨u,hu⟩ := point_vector hX hx hz A h₈ _ _ h₁
  obtain ⟨v,hv⟩ := point_vector hX hx hz A h₈ _ _ h₂
  exact ⟨u,v,hu,hv⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
