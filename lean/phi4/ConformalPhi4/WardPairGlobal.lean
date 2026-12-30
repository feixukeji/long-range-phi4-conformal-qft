import ConformalPhi4.WardPairRoots
import ConformalPhi4.WardNoiseSlope

/-! The weighted product estimate with the spare output weight.
Each radius condition is independent of the other norm. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint.Pair
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
  {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) {S : Finset Label}
  (hc : InCouplingRange A gbar (1/6) u.g u.m)
  (J : ∀ X, Activity σ hσ X) (hj : SupportedOnPolymers L 0 (fun X => J X))
  (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (J X) ≠ ⊤)
  (ht : ∀ X, zeroFieldNorm (referenceRadius L e) (J X) ≠ ⊤)
  (τ : ℂ)
variable {K₃ C₃ G₃ γ₃ p₃ : ℝ}
  (H' : LocalEstimates K₁ K₃ Kv C₃ A (2*κ) (2*κ') c γ₃ G₃ σ L hσ e gbar p₃ D M)
  {r : Sm → ℝ} {b : ℝ} (hr : Noise M.P r b)
  (hg : 0 < gbar) (hd : 0 ≤ scalingDimension e)
  {k : ℝ} (hs : 3*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ k)
  (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z) (hS : Ok (Tch L) S)
variable (hK : SupportedOnPolymers L 0 (fun X => K X))
  (hw : SupportedOnPolymers L 0 (fun X => w X))
  (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
  (hF : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => K X) ≠ ⊤)
  (hW : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
  (hT : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => K X) ≠ ⊤)
  (hU : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => w X) ≠ ⊤)
open Step
attribute [local irreducible] Dg
variable (hl : (4096:ℝ)^9 ≤ L) {β : ℝ} (hβ : 0 < β)
  (hsmall : Dg L * (price L * β) ≤ 1)

lemma base_weight (L : ℕ) (Z : Finset Blk) :
    polymerWeight L 15 Z * ENNReal.ofReal ((2:ℝ)^Z.card) =
      ENNReal.ofReal (gw (base L) Z) := by
  unfold base
  rw [polymerWeight,← ENNReal.ofReal_mul (by positivity),gw_const
    (c := 2^16*(L:ℝ)^5) (fun _ _ => rfl)]
  have he : (2:ℝ)^((15:ℝ)*Z.card) = ((2:ℝ)^15)^Z.card := by
    rw [← pow_mul,← Real.rpow_natCast (2:ℝ) (15*Z.card),Nat.cast_mul,Nat.cast_ofNat]
  rw [he,pow_mul (L:ℝ),mul_right_comm,← mul_pow,← mul_pow,show (2:ℝ)^15*2 = 2^16 by norm_num]


theorem global_sum (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    {n f : Finset Blk → ℝ≥0∞} {β d : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ β)
    (hs : ∀ X, ¬ IsPoly L 0 X → n X = 0)
    (hn : polymerNorm L 0 0 n ≤ ENNReal.ofReal β)
    (hsmall : Dg L * (price L * (β+d)) ≤ 1)
    (hf : ∀ Z, IsPoly L 1 Z → f Z ≤
      ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) (fun X => (n X).toReal) d Z)) :
    polymerNorm L 1 15 f ≤ ENNReal.ofReal (price L * (β+d)) := by
  let k (X) := (n X).toReal
  have hk (X) : 0 ≤ k X := ENNReal.toReal_nonneg
  have hk' (X) (hx : ¬ IsPoly L 0 X) : k X = 0 := by simp [k,hs X hx]
  have hm := majorant_pos (L := L) hk hd
  have hg (Z) : 0 ≤ gw (base L) Z := prod_nonneg fun _ _ => by unfold base; positivity
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let A := S.biUnion (fun Z => nb Z.val)
  have hA (l) (h : l ∈ A) : l.lev = 1 := by
    obtain ⟨Z,_,hl⟩ := mem_biUnion.mp h
    exact nb_lev Z.property.1.2 _ hl
  have hsub (Z) (hZ : Z ∈ S) : nb Z.val ⊆ A := fun _ h => mem_biUnion.mpr ⟨_,hZ,h⟩
  have h := majorant_sum ho hl hA hk hk' hd hb (pinned ho hb hs hn hA) hsmall x.val
  have h₁ : S.image Subtype.val ⊆ A.powerset.filter (fun Z => x.val ∈ Z) := by
    intro Z hZ
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hZ
    exact mem_filter.mpr ⟨mem_powerset.mpr ((self_nb _).trans (hsub W hW)),W.property.2⟩
  have ht := ENNReal.ofReal_le_ofReal ((sum_le_sum_of_subset_of_nonneg h₁
    (fun Z _ _ => mul_nonneg (hg Z) (hm A Z))).trans h)
  rw [ENNReal.ofReal_sum_of_nonneg (fun Z _ => mul_nonneg (hg Z) (hm A Z)),
    sum_image (fun _ _ _ _ h => Subtype.ext h)] at ht
  refine (sum_le_sum (fun Z hZ => ?_)).trans ht
  refine (mul_le_mul_of_nonneg_left (hf Z.val Z.property.1) zero_le).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),← mul_assoc,base_weight,ENNReal.ofReal_mul (hg _)]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (majorant_mono ho hA Z.property.1 (hsub Z hZ) hk hd)) zero_le



lemma global_charged {n f : Finset Blk → ℝ≥0∞} {d : ℝ≥0∞} {β : ℝ}
    (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    (hzero : ∀ X, ¬ IsPoly L 0 X → n X = 0) (hb : 0 ≤ β)
    (hn : polymerNorm L 0 0 n + d ≤ ENNReal.ofReal β)
    (hsmall : Dg L * (price L * β) ≤ 1)
    (hf : ∀ Z, IsPoly L 1 Z → f Z ≤ ENNReal.ofReal b * localMax L Z n d) :
    polymerNorm L 1 15 f ≤ ENNReal.ofReal b * ENNReal.ofReal (price L * β) := by
  let u := polymerNorm L 0 0 n
  have hfin : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hn)
  have hu : u.toReal + d.toReal ≤ β := by
    apply (ENNReal.ofReal_le_ofReal_iff hb).mp
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le).trans hn
  have hp := price_pos ho
  have hv := mul_le_mul_of_nonneg_left hu hp.le
  have hm := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)).trans hsmall
  refine (polymerNorm_mono_poly hf).trans ?_
  rw [polymerNorm_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact (global_sum ho hl ENNReal.toReal_nonneg ENNReal.toReal_nonneg hzero
    (ENNReal.ofReal_toReal hfin).symm.le hm (fun _ _ => le_rfl)).trans (ENNReal.ofReal_le_ofReal hv)


include H hk ha hh T hc hj hf ht H' hr hg hd hs in
theorem fluct_global (hl : (4096:ℝ)^9 ≤ L) {β : ℝ} (hb : 0 ≤ β)
    (hsmall : Dg L * (price L * β) ≤ 1) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let F := fluct ho e D.cov M.P u J r τ
    let U := totalCost L h t κ K₀ CL gbar J τ
    let v := ENNReal.ofReal b * ENNReal.ofReal (price L * β)
    (∀ Z, Regular (F Z)) ∧
      (U.1 ≤ ENNReal.ofReal β → globalFieldNorm L 1 15 h k F ≤ v) ∧
      (U.2 ≤ ENNReal.ofReal β → globalZeroNorm L 1 15 t F ≤ v) := by
  intro h t F U v
  have h₁ (Z) := fluct_local H hk ha hh T hc J hj hf ht τ H' hr hg hd hs Z
  have hz₀ (X) (hX : ¬ IsPoly L 0 X) : (J X).toFun = fun _ => 0 := funext (hj X hX)
  refine ⟨fun Z => (h₁ Z).1,fun hU => ?_,fun hU => ?_⟩
  · refine global_charged (n := hCost h κ J)
      (d := ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))) ho hl ?_ hb hU
      hsmall (fun Z _ => (h₁ Z).2.1)
    intro X hX; simp [hCost,hz₀ X hX,fieldNorm]
  · refine global_charged (n := tCost h t κ K₀ J)
      (d := ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar)) ho hl ?_ hb
      ((add_le_add (star_total J h t κ K₀) le_rfl).trans hU) hsmall (fun Z _ => (h₁ Z).2.2)
    intro X hX; simp [tCost,starExpense,hz₀ X hX,fieldNorm,zeroFieldNorm]


end
end ConformalPhi4.BMS.Joint.Pair
