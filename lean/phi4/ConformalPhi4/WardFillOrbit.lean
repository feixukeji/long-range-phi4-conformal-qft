import ConformalPhi4.WardFillDistance
import ConformalPhi4.WardHoleMask

/-! Canonical contact activity and collection in finite domains. The
coefficient agrees with the contact term in the insertion formula. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable {B₀ : Finset Blk} (hb : IsPoly P.L 0 B₀)
  (hy : y.lev = 0) (he : P.A*ε ≤ 1) (hu : UnitsSmall P ε)

def contact (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (B₀ : Finset Blk) (v : Data A) : Data A :=
  fun X φ => Ins.mergeAt (Tch P.L) X B₀
    (fun l => Complex.exp (-BMS.Unit.eval (potentialAt A g m k) φ {l}))
    (BMS.Unit.eval (A.bulkInput g m k) φ)
    (fun Y => if Apart (Tch P.L) Y B₀ then 0 else BMS.Unit.eval v φ Y) X

lemma contact_eq {K : Family A} (hK : values K = A.bulkInput g m k) (B₀ : Finset Blk)
    (v : A.V y) :
    contact A g m k B₀ v.val =
      Fill.join P.L (A.physicalWeight g m k) K (A.representative v) B₀ := by
  funext X φ
  have hv (l) : Complex.exp (-BMS.Unit.eval (potentialAt A g m k) φ {l}) =
      BMS.Unit.cell (A.physicalWeight g m k) φ l := by
    by_cases h : l ∈ X
    · rw [BMS.Unit.eval,dif_pos (singleton_subset_iff.mpr h),BMS.Unit.cell,dif_pos h]; rfl
    rw [BMS.Unit.eval,dif_neg (mt singleton_subset_iff.mp h),BMS.Unit.cell,dif_neg h,neg_zero,
      Complex.exp_zero]
  have hw : BMS.Unit.eval v.val φ = fun W => readSub (A.representative v) W φ := by
    rw [← rep_eq v]; rfl
  rw [contact,Fill.join_eq (Subset.refl X),funext hv,hw,← hK]
  rfl

include H in
theorem update (k : ℕ) (B₀ : Finset Blk) (hB : B₀ ⊆ Λ) (v : A.V y)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ Λ) :
    let s := BMS.Unit.cell (A.physicalWeight g m k) φ
    let a := BMS.Unit.eval (A.bulkInput g m k) φ
    let w := BMS.Unit.eval v.val φ
    insertOne (Tch P.L) Λ s a w =
      insertTwo (Tch P.L) Λ s a (BMS.Unit.eval (unitMark A g m k B₀) φ) w +
        insertOne (Tch P.L) Λ s a (BMS.Unit.eval (contact A g m k B₀ v.val) φ) := by
  intro s a w
  obtain ⟨K,hK⟩ := H.represents k
  have hK' : values (A := A) K = A.bulkInput g m k := hK
  have hw : w = fun W => readSub (A.representative v) W φ := by unfold w; rw [← rep_eq v]; rfl
  have ha : a = fun W => readSub K W φ := by unfold a; rw [← hK']; rfl
  rw [hw,ha,unit_eq hK',contact_eq hK']
  exact Fill.update P.odd K (A.representative v) (A.physicalWeight g m k) hB φ

include H he hb in
lemma contact_support (k : ℕ) (v : A.V y) :
    AtMark A 0 (B₀ ∪ {y}) (contact A g m k B₀ v.val) := by
  obtain ⟨K,hK⟩ := H.represents k
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  rw [contact_eq (K := K) hK]
  exact ⟨Fill.support hs (rep_support v) hb,fun X => Fill.covers (rep_anchor v),
    Fill.regular (H.physical_good he k hb) (rep_anchor v) K P.L⟩

lemma base_bounds (P : Plan N) {p : ℝ} (hp : -1 ≤ p) (hp' : p ≤ 0) :
    1 ≤ Fill.base P.L p ∧ Fill.base P.L p ≤ (P.L:ℝ)^5 := by
  unfold Fill.base
  constructor
  · have ht := Real.rpow_le_rpow_of_exponent_le one_le_two hp
    rw [Real.rpow_neg_one] at ht
    exact le_trans (by norm_num : (1:ℝ) ≤ 2⁻¹ * 8)
      (mul_le_mul ht (eight P) (by norm_num) (by positivity))
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two hp')

def fillPrice (P : Plan N) (B₀ : Finset Blk) := Fill.unitPrice ((P.L:ℝ)^5) 1 B₀.card

lemma fill_pos (P : Plan N) (B₀ : Finset Blk) : 0 < fillPrice P B₀ := by
  have := zero_lt_one.trans P.L1
  unfold fillPrice Fill.unitPrice; positivity

include H he hu hb hy in
theorem contact_cost (k : ℕ) (v : A.V y) {p : ℝ} (hp : -1 ≤ p) (hp' : p ≤ 0)
    (hd : d = 0 ∨ BlockGap B₀ {y} d) :
    let F := contact A g m k B₀ v.val
    let a := ENNReal.ofReal (fillPrice P B₀ * (2:ℝ)^(-d/2))
    large A 0 p P.κ F ≤ a * large A 0 (p+1) P.κ v.val ∧
    star A 0 p F ≤ a * star A 0 (p+1) v.val := by
  intro F a
  obtain ⟨K,hK⟩ := H.represents k
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hg := H.physical_good he k hb
  have h := H.unit_rates he k
  rw [← hK] at h
  have h₁ := h.1.trans (ENNReal.ofReal_le_ofReal (by linarith [hu.1] : unitField P ε ≤ 1))
  have h₂ := h.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hu.2] : unitStar P ε ≤ 1))
  obtain ⟨h₃,h₄⟩ := base_bounds P hp hp'
  have h₅ : ENNReal.ofReal (Fill.unitPrice (Fill.base P.L p) 1 B₀.card * (2:ℝ)^(-d/2)) ≤ a := by
    apply ENNReal.ofReal_le_ofReal
    unfold fillPrice Fill.unitPrice
    have := zero_le_one.trans h₃
    gcongr
  have hf : globalCost P.L 0 0 A.S.rg.h (some P.κ) (fun X => A.representative v X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v).field
  have ht : globalCost P.L 0 0 A.S.rg.t none (fun X => A.representative v X) ≠ ⊤ := by
    rw [rep_eq]; exact (Anchored.spec v).star
  have h₆ := Fill.distance hg P.odd hs (rep_support v) hb (rep_anchor v) A.radius_pos.le
    (.inl rfl) (by simpa using P.κp.le : ∀ a, some P.κ = some a → 0 ≤ a)
    hf hy h₃ hp' zero_le_one h₁ hd
  have h₇ := Fill.distance hg P.odd hs (rep_support v) hb (rep_anchor v) (zero_le_one.trans A.ref_one)
    (.inr rfl) (q := none) (by simp) ht hy h₃ hp' zero_le_one h₂ hd
  rw [rep_eq] at h₆ h₇
  unfold F
  rw [contact_eq (K := K) hK]
  exact ⟨h₆.trans (mul_le_mul_of_nonneg_right h₅ zero_le),
    h₇.trans (mul_le_mul_of_nonneg_right h₅ zero_le)⟩

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
