import ConformalPhi4.WardBulkShare

/-! Derivative of a block weight after collecting ordinary polymers
around it. The empty cell value cancels exactly the terms in which
the block is already occupied. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open BMS.Wick Volume EndPoint FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
variable {X : Finset Blk} {y : Blk} {n : ℕ} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open Ins Polymer Cluster
variable {k : Family A} (hk : values k = A.bulkInput g m n) (hy : y.lev = 0)
  (hs : UnitsSmall P ε)

def touchingFactor (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) : Data A :=
  fun X φ => ∑ S ∈ (fat (Tch P.L) X {y}).filter (fun S => {y} ∪ U S = X),
    if y ∈ U S then 0 else ∏ Z ∈ S, BMS.Unit.eval (A.bulkInput g m n) φ Z

def cellInsertion (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent) : Data A :=
  fun X φ => if h : y ∈ X then
    dotCell A g m n x y (restrictField (singleton_subset_iff.mpr h) φ) *
      touchingFactor A g m n y X φ else 0

def blockData (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (y : Blk) (x : A.Tangent) :=
  cellInsertion A g m n y x + share A y (dotK A g m n x)

include hk in
theorem cellInsertion_eq (x : A.Tangent) (y : Blk) :
    cellInsertion A g m n y x =
      BMS.Unit.mark P.L (dotCell A g m n x) k {y} -
      BMS.Unit.mark P.L (fun _ _ => 0) k {y} := by
  funext X φ
  have h (v : ∀ i, BMS.Field A.S.rg.σ A.S.rg.hσ {i} → ℂ) :
      BMS.Unit.mark P.L v k {y} X φ = unitA (Tch P.L) X (BMS.Unit.cell v φ)
        (BMS.Unit.eval (A.bulkInput g m n) φ) {y} X := by
    rw [← hk]
    have hv := BMS.Unit.eval_mark (L := P.L) (v := v) (K := k) (B := {y}) φ subset_rfl
    rw [BMS.Unit.eval,dif_pos subset_rfl] at hv
    exact hv
  rw [Pi.sub_apply,Pi.sub_apply,h,h,unitA,unitA,← sum_sub_distrib,cellInsertion]
  by_cases hy : y ∈ X
  swap
  · rw [dif_neg hy]
    symm
    refine sum_eq_zero fun S hS => False.elim (hy ?_)
    rw [← (mem_filter.mp hS).2]
    exact mem_union_left _ (mem_singleton_self _)
  rw [dif_pos hy,touchingFactor,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  by_cases hs : y ∈ U S
  · have he : ({y} : Finset Blk) \ U S = ∅ := sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hs)
    rw [he,prod_empty,prod_empty,if_pos hs,mul_zero,sub_self]
  have he : ({y} : Finset Blk) \ U S = {y} := by ext; simp; aesop
  rw [he,prod_singleton,prod_singleton,if_neg hs,BMS.Unit.cell,BMS.Unit.cell,dif_pos hy,dif_pos hy,
    zero_mul,sub_zero]

lemma good_empty (A : D.Dynamics P ε) (y : Blk) :
    BMS.Unit.Good (hσ := A.S.rg.hσ) {y} A.S.rg.h A.S.rg.t (fun _ _ => 0) := by
  refine fun l _ => ⟨Regular.const _,fun φ => ?_⟩
  exact ⟨(fieldJet_const_le φ _ 0).trans (by simp),(fieldJet_const_le φ _ 0).trans (by simp)⟩

include H he hs hk hy in
theorem unit_direction {v : ∀ i, BMS.Field A.S.rg.σ A.S.rg.hσ {i} → ℂ}
    (hv : BMS.Unit.Good {y} A.S.rg.h A.S.rg.t v)
    (hr : ∀ i φ, conj (v i φ) = v i φ) :
    ∃ z : RealAt A y, z.val.val = BMS.Unit.mark P.L v k {y} ∧
      Anchored.size z.val ≤ fillPrice P {y} := by
  have hp := single_poly P.L hy
  have ht := H.unit_rates he.1.1 n
  have hu : SupportedOnPolymers P.L 0 (fun X => k X) := by
    change SupportedOnPolymers P.L 0 (values k)
    rw [hk]; exact stepInputK_supported _ (H.adm n).support
  have hf := ht.1.trans (ENNReal.ofReal_le_ofReal (by linarith [hs.1] : unitField P ε ≤ 1))
  rw [← hk] at hf
  have hb : Volume.large A 0 0 P.κ (BMS.Unit.mark P.L v k {y}) ≤ ENNReal.ofReal (fillPrice P {y}) :=
    Fill.unit_global_cost hv P.odd hu hp A.radius_pos.le (.inl rfl) (q := some P.κ) (by simpa using P.κp.le) hf
  have h₀ := hv.pure_anchored hp (mem_singleton_self y) A.radius_pos.le
    (zero_le_one.trans A.ref_one) P.κp.le
  have hm : AtMark A 0 {y} (BMS.Unit.mark P.L v k {y}) := by
    refine ⟨?_,?_,fun Y => (h₀.regular Y).add (hv.correction_regular Y)⟩
    · intro Y hn φ
      rw [BMS.Unit.mark,Pi.add_apply,Pi.add_apply,h₀.support Y hn,
        BMS.Unit.correction_support hp hu Y hn,zero_add]
    intro Y hn φ
    rw [BMS.Unit.mark,Pi.add_apply,Pi.add_apply,BMS.Unit.correction_off hn,add_zero,
      BMS.Unit.pureWeight,if_neg (fun (h : Y = {y}) => hn (h.symm ▸ subset_rfl))]
  have hr' : RealData (values k) := by
    rw [hk]; exact stepInput_real (A.input_real g m n) (H.adm n).support _
  have hpos := (fill_pos P {y}).le
  obtain ⟨z,hz,hz',_⟩ := real_vector hpos hpos hm (mem_singleton_self _)
    (BMS.Reality.unit P.L _ hr' hr) hb ((PairPlan.mixed_le he _).trans hb)
  exact ⟨z,hz,hz'⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
