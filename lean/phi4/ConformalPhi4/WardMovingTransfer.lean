import ConformalPhi4.WardMovingScalar
import ConformalPhi4.WardPairOperator

/-! Recover the two bounds on the residual on an arbitrary parent. -/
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

lemma transfer_at {x : Blk} (v : A.V y) (r : A.V x) (F : Volume.Data A)
    (he : r.val = toFineLayer P.L F) {b : ℝ} (hb : 0 ≤ b)
    (hh : Volume.large A 1 0 P.κ F ≤ ENNReal.ofReal b * fieldSize A 0 (A.representative v))
    (ht : Volume.star A 1 0 F ≤ ENNReal.ofReal b *
      (starSize A 0 (A.representative v) + ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) *
        fieldSize A 0 (A.representative v))) (hm : ModeReady P ε) :
    Anchored.size r ≤ b * Anchored.size v ∧ A.combined r ≤ 2 * b * A.combined v := by
  have hr := (Anchored.spec r).regular
  rw [he] at hr
  have hs := rename_smooth P.odd hr
  have h₁ : Anchored.size r ≤ b * Anchored.size v := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (apply_nonneg _ _))).mp
    rw [Anchored.size_eq,he,rename_apply,relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hs,
      ENNReal.ofReal_mul hb,rep_size]
    exact hh
  have h₂ : Anchored.starNorm r ≤ b * A.mixInput v := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (mix_nonneg _))).mp
    rw [Anchored.star_eq,he,rename_apply,relabelRemainder_globalZeroNorm P.odd.pos _ _ hs,
      ENNReal.ofReal_mul hb,mix_eq]
    exact ht
  refine ⟨h₁,?_⟩
  apply max_le
  · linarith only [h₂,mul_le_mul_of_nonneg_left (mixed_bound v hm) hb]
  · have hu : ε^2 * Anchored.size v ≤ A.combined v := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε),
      mul_le_mul_of_nonneg_left hu hb,mul_nonneg hb (combined_nn v)]

def coarseScalar (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.V y) :=
  ∑ X ∈ Flow.sm P.L y, A.movingCoeff g m k false v X •
    BMS.Unit.pureWeight (A.preWeight g m k) (nextRegion P.L X)

include H hm hL hy hv in
theorem Critical.after_scalar {r : A.V (parentMark P.L y)}
    (he : r.val = A.coarseScalar g m k v) {γ : ℝ}
    (hγ : γ = scalingDimension ε ∨ Anchored.even v = v ∧ γ = 2*scalingDimension ε) :
    Anchored.size (E.main v - r) ≤ constantRate P γ * Anchored.size v ∧
      A.combined (E.main v - r) ≤ 2 * constantRate P γ * A.combined v := by
  obtain ⟨o,_,ho⟩ := E.realize v
  have hs : (Volume.cover P.L {y}).card ≤ 8 := by simp [Volume.cover]
  have he' : Volume.values (A.representative v) = v.val := rep_eq v
  obtain ⟨hf,ht⟩ := Volume.projection_at hL hm.1.1 hm.1.2 A g m H k _ _ (rep_input hy v) hs
    y (mem_singleton_self _) o.K o.line o.bulk γ (by
      rcases hγ with h|⟨h,hγ⟩
      · exact Or.inl h
      refine Or.inr ⟨?_,hγ⟩
      rw [he']
      intro X φ
      rw [one_mul,← Anchored.flip_val,(Anchored.even_iff _).mp h])
  let F := o.line.bare - Volume.constantTerm A g m k (Volume.values (A.representative v))
  have heq : (E.main v - r).val = toFineLayer P.L F := by
    rw [Submodule.coe_sub,ho,o.main_eq,he]
    unfold F
    rw [map_sub,he',moving_scalar hy hv]; rfl
  exact transfer_at v _ F heq (constantRate_pos P γ).le hf ht hm

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
