import ConformalPhi4.WardRegionPrice
import ConformalPhi4.WardInitialUnit

/-! Physical and pre-extraction units on an arbitrary small anchor. -/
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

def regionField (P : Plan N) :=
  2^8 * (432*((P.CL+P.A)*P.A^(1/2:ℝ))) + 8*2^8 * fieldChange P

def regionStar (P : Plan N) :=
  2^8 * (432*((P.CL+P.A)*P.A^2)) + 8*2^8 * changePrice P

lemma region_pos (P : Plan N) : 0 < regionField P ∧ 0 < regionStar P := by
  have hc := P.Cp
  have ha := P.Ap
  have hf := fieldChange_pos P
  have ht := changePrice_pos P
  unfold regionField regionStar
  constructor <;> positivity

lemma cost_of_unit {b a : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal b ≤ unitCost P X a) : b ≤ boxPower P X * (2^8 * (432*a)) := by
  have hp := boxPower_pos P X
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hp.le,← boxPower_eq]; exact h

include H hr hu hX hx h₈ in
theorem Critical.region_unit (k : ℕ) :
    ∃ u v : A.V y, u.val = unitMark A g m (k+1) X ∧
      v.val = BMS.Unit.pureWeight (A.preWeight g m k) X ∧
      RealData u.val ∧ Anchored.even u = u ∧
      Anchored.size (u-v) ≤ boxPower P X * (regionField P * ε^(1/2:ℝ)) ∧
      Anchored.starNorm (u-v) ≤ boxPower P X * (regionStar P * ε^2) := by
  obtain ⟨K,hK⟩ := H.represents (k+1)
  obtain ⟨u,w,hu',hw,hf,ht,_⟩ := H.unit_estimate hr.2.2 hu hX h₈ hx hK
  let v : A.V y := ⟨_,(H.pre_region hr hX k).pure_anchored hX hx A.radius_pos.le
    (zero_le_one.trans A.ref_one) P.κp.le⟩
  obtain ⟨h₁,h₂⟩ := H.pure_gap hr hX h₈ k (v := v) hw rfl
  refine ⟨u,v,hu'.trans (unit_eq (K := K) hK X).symm,rfl,by rw [hu']; exact H.unit_real hK,
    H.unit_even hK hu',?_⟩
  have he := A.S.small.range.1
  have he₁ := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hp := P.Ap
  have hc := P.Cp
  have h₃ := cost_of_unit (by unfold unitField; positivity) hf
  have h₄ := cost_of_unit (by unfold unitStar; positivity) ht
  have hb := boxPower_pos P X
  have he' : ε ≤ ε^(1/2:ℝ) := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num))
  have hh := mul_le_mul_of_nonneg_left he' (fieldChange_pos P).le
  rw [show u-v = (u-w)+(w-v) from (sub_add_sub_cancel _ _ _).symm]
  constructor
  · refine (map_add_le_add _ _ _).trans ((add_le_add h₃ h₁).trans ?_)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hb.le
    unfold regionField unitField
    linarith only [hh]
  exact (map_add_le_add _ _ _).trans ((add_le_add h₄ h₂).trans_eq (by
    unfold regionStar unitStar; ring))

include H hr hX in
theorem Critical.region_spare (hs : D.BulkSpare P 10 ε) (k : ℕ)
    {u : A.V y} (he : u.val = unitMark A g m k X) :
    Spare u (Fill.unitPrice (Fill.base P.L 1) 1 X.card) := by
  obtain ⟨K,hK⟩ := H.represents k
  have h₁ : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have h₂ : globalCost P.L 0 1 A.S.rg.h (some P.κ) (fun X => K X) ≤ ENNReal.ofReal 1 := by
    rw [hK]
    exact (polymerNorm_weight_mono (by norm_num : (1:ℝ) ≤ 10) _).trans (hs A g m H k)
  refine ⟨by unfold Fill.unitPrice Fill.base; positivity,?_⟩
  rw [he,unit_eq (K := K) hK]
  exact Fill.unit_global_weight (H.physical_good hr.2.2 k hX)
    P.odd h₁ hX A.radius_pos.le (Or.inl rfl)
    (by simpa using P.κp.le : ∀ a, some P.κ = some a → 0 ≤ a) zero_le_one h₂

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
