import ConformalPhi4.WardRegionGap
import ConformalPhi4.WardSpare

/-! Changing the potential on at most eight blocks, then collecting
the full unit. The size of the box is retained explicitly. -/
open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Unit
noncomputable section
open Flow Flow.FC Tiling Projection Classical
set_option maxHeartbeats 1500000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {B X Y : Finset Blk} {h t κ r : ℝ}
  {v w : ∀ l : Blk, Field σ hσ {l} → ℂ}

lemma one_polymer {q : Option ℝ} {F : RemainderData σ hσ}
    (hf : ∀ Y, IsPoly L 0 Y → Y ≠ X → F Y = fun _ => 0) :
    globalCost L 0 0 r q F ≤ polymerWeight L 0 X * localCost r q (F X) := by
  refine iSup_le fun x => ?_
  let I := {Z : Finset Blk // IsPoly L 0 Z ∧ x.val ∈ Z}
  let f (Z : I) := polymerWeight L 0 Z.val * localCost r q (F Z.val)
  have hn (Z : I) (he : Z.val ≠ X) : f Z = 0 := by
    cases q <;> simp [f,localCost,hf Z.val Z.property.1 he,zeroFieldNorm,fieldNorm]
  change ∑' Z : I, f Z ≤ _
  by_cases hb : IsPoly L 0 X ∧ x.val ∈ X
  · let b : I := ⟨X,hb⟩
    rw [tsum_eq_single b (fun Z h => hn Z fun he => h (Subtype.ext he))]
  · have he (Z : I) := hn Z fun h => hb (h ▸ Z.property)
    simp [he]

lemma pure_gap_cost {v w : ∀ l : Blk, BMS.Field σ hσ {l} → ℂ}
    (hv : BMS.Unit.Good X h t v) (hw : BMS.Unit.Good X h t w)
    {q : Option ℝ} {r : ℝ} {b : ℝ≥0∞} (hn : 0 ≤ r) (he : r = h ∨ r = t)
    (hq : ∀ a, q = some a → 0 ≤ a)
    (hd : ∀ l ∈ X, localCost r q (fun ψ => v l ψ - w l ψ) ≤ b) :
    globalCost L 0 0 r q (BMS.Unit.pureWeight v X - BMS.Unit.pureWeight w X) ≤
      polymerWeight L 0 X * ((X.card:ℝ≥0∞)*2^X.card*b) := by
  have ho (Y : Finset Blk) (_ : IsPoly L 0 Y) (hy : Y ≠ X) :
      (BMS.Unit.pureWeight v X - BMS.Unit.pureWeight w X) Y = fun _ => 0 := by
    funext φ; simp [BMS.Unit.pureWeight,hy]
  refine (one_polymer (q := q) (r := r) (X := X) (F := pureWeight v X - pureWeight w X) ho).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have heq : (BMS.Unit.pureWeight v X - BMS.Unit.pureWeight w X) X =
      fun φ => (∏ l ∈ X, BMS.Unit.cell v φ l) - ∏ l ∈ X, BMS.Unit.cell w φ l := by
    funext φ; simp [BMS.Unit.pureWeight]
  rw [heq]
  exact BMS.Unit.product_gap hv hw hn he hq hd

end
end ConformalPhi4.BMS.Unit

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

def boxPower (P : Plan N) (X : Finset Blk) := (P.L:ℝ)^(5*X.card)

lemma boxPower_pos (P : Plan N) (X : Finset Blk) : 0 < boxPower P X := by
  have := zero_lt_one.trans P.L1; unfold boxPower; positivity

lemma boxPower_eq (P : Plan N) (X : Finset Blk) :
    polymerWeight P.L 0 X = ENNReal.ofReal (boxPower P X) := by simp [polymerWeight,boxPower]

lemma boxPower_small (P : Plan N) (h₈ : X.card ≤ 8) : boxPower P X ≤ (P.L:ℝ)^40 :=
  pow_le_pow_right₀ P.L1.le (by omega)

lemma small_mul (P : Plan N) (h₈ : X.card ≤ 8) {a b : ℝ} (ha : 0 ≤ a)
    (h : ENNReal.ofReal b ≤ polymerWeight P.L 0 X *
      ((X.card:ℝ≥0∞) * 2^X.card * ENNReal.ofReal a)) :
    b ≤ boxPower P X * (8 * 2^8 * a) := by
  have hP := boxPower_pos P X
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [boxPower_eq] at h
  rw [ENNReal.ofReal_mul hP.le,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num)]
  simp only [ENNReal.ofReal_ofNat]
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul ?_ ?_ zero_le zero_le) zero_le) zero_le)
  · exact_mod_cast h₈
  exact pow_le_pow_right₀ (by norm_num) h₈

include H hr hX in
theorem Critical.pre_region (k : ℕ) : BMS.Unit.Good X A.S.rg.h A.S.rg.t (A.preWeight g m k) :=
  fun l hl => H.pre_good hr (hX.2 l hl) k l (mem_singleton_self _)

include H hr hX h₈ in
theorem Critical.pure_gap (k : ℕ) {u v : A.V y}
    (hu : u.val = BMS.Unit.pureWeight (A.physicalWeight g m (k+1)) X)
    (hv : v.val = BMS.Unit.pureWeight (A.preWeight g m k) X) :
    Anchored.size (u-v) ≤ boxPower P X * (8*2^8*(fieldChange P * ε)) ∧
    Anchored.starNorm (u-v) ≤ boxPower P X * (8*2^8*(changePrice P * ε^2)) := by
  have hp := H.physical_good hr.2.2 (k+1) hX
  have hq := H.pre_region hr hX k
  have hc := fieldChange_pos P
  have hd := changePrice_pos P
  have he := A.S.small.range.1
  constructor
  · apply small_mul P h₈ (by positivity)
    rw [Anchored.size_eq,Submodule.coe_sub,hu,hv]
    exact BMS.Unit.pure_gap_cost (L := P.L) hp hq A.radius_pos.le (Or.inl rfl)
      (q := some P.κ) (by simpa using P.κp.le) (fun l hl => H.gap_field hr (hX.2 l hl) k)
  · apply small_mul P h₈ (by positivity)
    rw [Anchored.star_eq,Submodule.coe_sub,hu,hv]
    exact BMS.Unit.pure_gap_cost (L := P.L) hp hq (zero_le_one.trans A.ref_one) (Or.inr rfl)
      (q := none) (by simp) (fun l hl => H.gap_star hr (hX.2 l hl) k)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
