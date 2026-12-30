import ConformalPhi4.WardJointRoots
import ConformalPhi4.WardLayerHyp

/-! Sum the anchored global norm of a stretched fluctuation. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound Step
namespace Joint
attribute [local irreducible] Dg

lemma base_weight (L : ℕ) (Z : Finset Blk) :
    polymerWeight L 14 Z * ENNReal.ofReal ((2:ℝ)^Z.card) =
      ENNReal.ofReal (gw (base L) Z) := by
  unfold base
  rw [polymerWeight,← ENNReal.ofReal_mul (by positivity),gw_const
    (c := 2^15*(L:ℝ)^5) (fun _ _ => rfl)]
  have he : (2:ℝ)^((14:ℝ)*Z.card) = ((2:ℝ)^14)^Z.card := by
    rw [← pow_mul,← Real.rpow_natCast (2:ℝ) (14*Z.card),Nat.cast_mul,Nat.cast_ofNat]
  rw [he,pow_mul (L:ℝ),mul_right_comm,← mul_pow,← mul_pow,show (2:ℝ)^14*2 = 2^15 by norm_num]

lemma pinned (ho : Odd L) {n : Finset Blk → ℝ≥0∞} {β : ℝ} (hb : 0 ≤ β)
    (hs : ∀ X, ¬ IsPoly L 0 X → n X = 0)
    (hn : polymerNorm L 0 0 n ≤ ENNReal.ofReal β)
    {A : Finset Blk} (hA : ∀ l ∈ A, l.lev = 1) (y : Blk) :
    ∑ X ∈ (kids L A).powerset.filter (fun X => y ∈ X), ((L:ℝ)^5)^X.card*(n X).toReal ≤ β := by
  by_cases hy : y ∈ kids L A
  · have hp := finite_pinned (b := fun X => (n X).toReal) (L := L) hb
      ((polymerNorm_mono_poly fun X _ => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le).trans hn)
      (kids_level ho (i := 0) hA) (fun X h => by rw [hs X (fun hi => h hi.1),ENNReal.toReal_zero]) hy
    simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using hp
  rw [filter_false_of_mem (fun X hx h => hy (mem_powerset.mp hx h)),sum_empty]
  exact hb

theorem global_sum (ho : Odd L) (hl : (4096:ℝ)^9 ≤ L)
    {n f : Finset Blk → ℝ≥0∞} {β d : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ β)
    (hs : ∀ X, ¬ IsPoly L 0 X → n X = 0)
    (hn : polymerNorm L 0 0 n ≤ ENNReal.ofReal β)
    (hsmall : Dg L * (price L * (β+d)) ≤ 1)
    (hf : ∀ Z, IsPoly L 1 Z → f Z ≤
      ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) (fun X => (n X).toReal) d Z)) :
    polymerNorm L 1 14 f ≤ ENNReal.ofReal (price L * (β+d)) := by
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


variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
variable {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y)

include H hk ha hh in
theorem stretch_global (hl : (4096:ℝ)^9 ≤ L)
    {r : ℝ} (hd : 0 ≤ scalingDimension e) (hs : 3*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ r)
    (hg : 0 < gbar) (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hK : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    {B b : ℝ} (hCL : CL ≤ B) (hprice : price L ≤ B) (hb : 0 < b)
    (hsmall : Dg L * (price L * b) ≤ 1) (τ z : ℂ) :
    let h := activityRadius c gbar
    let a := (stepCost K w L e gbar κ c K₀ B 0).1
    let t := ENNReal.ofReal ‖τ‖ * a + ENNReal.ofReal ‖z‖ * globalFieldNorm L 0 0 h κ (fun X => w X)
    t ≤ ENNReal.ofReal b →
    globalFieldNorm L 1 14 h r (T.stretch τ z) ≤ ENNReal.ofReal B * t := by
  intro h a t ht
  let n := paintCost h κ K w τ z
  let d := ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))
  let f := polymerNorm L 0 0 n
  have hf : f + d ≤ t := by
    have h₁ := (perturb_le (paintBase K τ) w L 0 0 h κ 0 z).1.trans
      (paint_cost L h 0 κ K w τ z).1
    have h₂ := mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hg.le (1/4:ℝ)))) (show (0:ℝ≥0∞) ≤ ENNReal.ofReal ‖τ‖ from zero_le)
    refine (add_le_add h₁ h₂).trans_eq ?_
    simp only [t,a,stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero,mul_add]
    rw [add_right_comm]
  have hf' : f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans (hf.trans ht))
  have hn : SupportedOnPolymers L 0 (fun X => paint K w τ z X) := by
    intro X hx φ
    change τ*K X φ + z*w X φ = 0
    rw [show K X φ = 0 from hK _ hx _,show w X φ = 0 from hw _ hx _]
    ring
  have hzero (X) (hx : ¬ IsPoly L 0 X) : n X = 0 := by
    have he : (paint K w τ z X).toFun = fun _ => 0 := funext (hn X hx)
    simp [n,paintCost,he,fieldNorm]
  have hfd : ENNReal.ofReal (f.toReal + d.toReal) ≤ t := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le).trans hf
  have hp := price_pos ho
  have hsm := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((ENNReal.ofReal_le_ofReal_iff hb.le).mp (hfd.trans ht)) hp.le) (Nat.cast_nonneg (Dg L))).trans hsmall
  refine (global_sum ho hl ENNReal.toReal_nonneg ENNReal.toReal_nonneg hzero
    (ENNReal.ofReal_toReal hf').symm.le hsm (fun Z hz =>
      stretch_local H hk ha hh T hd hs hg hc hz (supported_finite ho.pos hn hf'))).trans ?_
  rw [ENNReal.ofReal_mul hp.le]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal hprice) hfd zero_le zero_le

end Joint
end
end ConformalPhi4.BMS
