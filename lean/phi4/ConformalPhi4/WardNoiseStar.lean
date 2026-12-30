import ConformalPhi4.WardNoiseAverage

/-! Independent zero-field costs for all compatible families. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Joint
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

lemma jet_of_fluct {h α : ℝ} {F : Kernel σ hσ X} {b : ℝ≥0∞} (hk : 0 ≤ κ)
    (hF : fluctNorm h κ α F ≤ b) (ζ : Field σ hσ X) :
    zeroFieldNorm h (F ζ) ≤ b * ENNReal.ofReal (jointReg κ α ζ 0) := by
  have hp : 0 < fluctReg κ α ζ := by unfold fluctReg largeReg; positivity
  have hm : fluctReg κ α ζ ≤ jointReg κ α ζ 0 := by
    rw [jointReg,add_zero,Projection.zero_reg,mul_one]
    exact le_mul_of_one_le_left hp.le (Real.one_le_exp (mul_nonneg hk
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hm) zero_le)
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    ((le_iSup (f := fun z => zeroFieldNorm h (F z) / ENNReal.ofReal (fluctReg κ α z)) ζ).trans hF)

include H hk hj hf ht in
lemma star_left (X : Finset Blk) (ζ : Field σ hσ X) :
    zeroFieldNorm (referenceRadius L e) ((J X).shift ζ) ≤
      ENNReal.ofReal K₀ * starExpense (activityRadius c gbar) (referenceRadius L e) κ J X *
        ENNReal.ofReal (jointReg κ (fluctuationStrength L e κ') ζ 0) := by
  by_cases hx : IsPoly L 0 X
  · exact jet_of_fluct hk (H.fluctNorm_shift hx (J X) (hf X) (ht X)) ζ
  have hj' : ((J X).shift ζ).toFun = fun _ => 0 := funext fun _ => hj X hx _
  simp [hj',zeroFieldNorm]

include H hk hc in
lemma star_right (l : Blk) (hl : l.lev = 0) (ζ : Field σ hσ {l}) :
    zeroFieldNorm (referenceRadius L e) (T.stretchP τ l ζ) ≤
      ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar) *
        ENNReal.ofReal (jointReg κ (fluctuationStrength L e κ') ζ 0) := by
  rw [mul_assoc]
  exact (fieldJet_smul_le τ (T.P l ζ) _ 0).trans
    (mul_le_mul_of_nonneg_left (jet_of_fluct hk (T.local_bounds H hc l hl).2 ζ) zero_le)

lemma label_regular (i : Label) (ζ : Field σ hσ (site i)) :
    Regular (label J (T.stretchP τ) i ζ) := by
  cases i
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

include H hk hc hj hf ht in
theorem star_product (hS : Ok (Tch L) S) (hy : ∀ x ∈ occ S, x.lev = 0)
    (ζ : Field σ hσ (occ S)) :
    let t := referenceRadius L e
    let n := fun X => ENNReal.ofReal K₀ * starExpense (activityRadius c gbar) t κ J X
    let d := ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar)
    let a := ∏ i ∈ S, charge n d i
    a ≠ ⊤ ∧ zeroFieldNorm t (pieces (label J (T.stretchP τ)) S ζ) ≤
      a * ENNReal.ofReal (jointReg κ (fluctuationStrength L e κ') ζ 0) := by
  intro t n d a
  let α := fluctuationStrength L e κ'
  constructor
  · refine ENNReal.prod_ne_top fun i _ => ?_
    cases i with
    | inl X =>
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨ht X,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf X)⟩)
    | inr _ => exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have he : jointReg κ α ζ 0 = ∏ x ∈ occ S, block κ α ζ 0 x :=
    joint_restrict κ α ζ 0 (Subset.refl _)
  rw [he]
  have ht₀ : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine pieces_jet ht₀ (site_disjoint ho.pos hS) (sites S)
    (fun i _ => label_regular T J τ i) ζ 0 _ (block_nonneg _ _ _ _) ?_
  intro i hi h
  rw [← joint_restrict κ α ζ 0 h,map_zero]
  cases i with
  | inl X => exact star_left H hk J hj hf ht X _
  | inr l => exact star_right H hk T hc τ l (hy l (mem_union_right _ (mem_toRight.mpr hi))) _

end
end ConformalPhi4.BMS.Joint
