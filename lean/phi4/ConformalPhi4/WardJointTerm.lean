import ConformalPhi4.WardJointLabels

/-! Full field norm of one compatible family, integrated on its occupied
support. The regulator parameter in the output can be smaller. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
open Polymer Reblock Extraction Cluster ActBound
namespace Joint

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
variable {ho : Odd L} {u : StepInput σ hσ} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y) {S : Finset Label}
  {r : ℝ} (hd : 0 ≤ scalingDimension e) (hs : 3*κ * (L:ℝ)^(1-2*scalingDimension e) ≤ r)
  (hg : 0 < gbar) (hc : InCouplingRange A gbar (1/6) u.g u.m)

def term (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K w : ∀ X, Activity σ hσ X) (Z : Finset Blk) (τ z : ℂ)
    (S : Finset Label) (φ : Field σ hσ Z) :=
  if hz : IsPoly L 1 Z then
    let ψ := shrinkField ho (scalingDimension e) (X := kids L Z)
      (fun _ h => (mem_kids ho (i := 0) hz.2).mp h) φ
    wgt (up (L := L)) (Tch L) (kids L (nb Z))
      (fun a : Sm → ℂ => ∫ ζ, a ζ ∂μ)
      (fun l => singleWeight u.g u.m (ctAt L e D) l ψ)
      (fun X ζ => readSub (paint K w τ z) X (restrictSmooth σ hσ _ ζ + ψ))
      (fun l ζ => τ * (singleWeight u.g u.m (D.C 0) l (restrictSmooth σ hσ _ ζ + ψ) -
        singleWeight u.g u.m (ctAt L e D) l ψ)) S
  else 0

variable {τ z : ℂ}

lemma term_eq (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z)
    (hS : Ok (Tch L) S) (τ z : ℂ) :
    term ho e D.cov M.P u K w Z τ z S =
      fun φ => (∫ ζ, pieces (label (paint K w τ z) (T.stretchP τ)) S
          (restrictSmooth σ hσ (occ S) ζ)
          (shrinkField ho (scalingDimension e) (fun _ h => he ▸ mem_supp_cl h) φ) ∂M.P) *
        uncovered L e D.cov u.g u.m (occ S) φ := by
  have hu : units (up (L := L)) (kids L (nb Z)) Z = kids L Z := by
    ext x
    rw [units,mem_filter,mem_kids ho (i := 0) (nb_lev hz.2),mem_kids ho (i := 0) hz.2]
    exact ⟨And.right,fun h => ⟨self_nb _ h,h⟩⟩
  funext φ
  simp only [term,dif_pos hz,wgt,if_pos hS,he,hu,Extraction.wt,Pi.mul_apply,prod_apply]
  rw [uncovered_eq ho e D.cov _ _ hz.2 (fine_subset ho hz he)]
  exact congrArg (· * _) (integral_congr_ae (ae_of_all _ fun ζ => (pieces_eq T hz he τ z ζ φ).symm))

lemma term_zero (hz : IsPoly L 1 Z) (hS : ¬ Ok (Tch L) S) :
    term ho e D.cov M.P u K w Z τ z S = fun _ => 0 := by
  funext φ
  simp only [term,dif_pos hz,wgt,if_neg hS]

lemma cost_real {k : Finset Blk → ℝ} {d : ℝ} (hk : ∀ X, 0 ≤ k X) (hd : 0 ≤ d) (a : Label) :
    0 ≤ weight k d a := by
  apply mul_nonneg (by positivity)
  cases a; exact hk _; exact hd

include H hk ha hh hd hs hg hc T in
theorem term_bound (hz : IsPoly L 1 Z) (he : supp (cl (up (L := L))) S = Z)
    (hf : ∀ X, paintCost (activityRadius c gbar) κ K w τ z X ≠ ⊤) :
    let h := activityRadius c gbar
    let F := term ho e D.cov M.P u K w Z τ z S
    let k := fun X => (paintCost h κ K w τ z X).toReal
    let d := (ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))).toReal
    Regular F ∧ fieldNorm h r F ≤ ENNReal.ofReal ((2:ℝ)^Z.card *
      (if Ok (Tch L) S then ∏ a ∈ S, weight k d a else 0)) := by
  intro h F k d
  by_cases hS : Ok (Tch L) S
  swap
  · unfold F
    rw [term_zero hz hS]
    exact ⟨Regular.const _,by simp [fieldNorm]⟩
  have hy : ∀ x ∈ occ S, x.lev = 0 :=
    fun x hx => kids_level ho (i := 0) hz.2 x (fine_subset ho hz he hx)
  have hu (x) (hx : x ∈ occ S) : up (L := L) x ∈ Z := he ▸ mem_supp_cl hx
  have hp := label_product H hk ha hh T hg hc hS hy τ z hf
  obtain ⟨_,hb,hb'⟩ := hp.crude
  obtain ⟨hr,hj⟩ := H.twoField_average hk ha hh hy _ hp.smooth hp.regular hb hp.finite hb' hp.jet
  obtain ⟨hr',hj'⟩ := H.uncovered_bounds hk ha ho hg hc hz (occ S)
  unfold F
  rw [term_eq T hz he hS,if_pos hS]
  have hg' := hr.shrink ho hu _ hd
  refine ⟨hg'.mul hr', (fieldNorm_mul_bounded hg' hr' hh.le r (fun x => (hj' x).1)).trans ?_⟩
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    prod_weight ho.pos hS (show ∀ X, 0 ≤ k X from fun _ => ENNReal.toReal_nonneg)
      (show 0 ≤ d from ENNReal.toReal_nonneg),mul_comm ((2:ℝ≥0∞)^Z.card)]
  have hd' : ENNReal.ofReal d = ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ)) :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hk' : (fun X => ENNReal.ofReal (k X)) = paintCost h κ K w τ z :=
    funext fun X => ENNReal.ofReal_toReal (hf X)
  rw [hd',hk']
  refine mul_le_mul_of_nonneg_right (fieldNorm_le_of_jet fun φ => ?_) zero_le
  exact (fieldJet_shrink_le ho hd hu hr h φ).trans ((hj _).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (joint_dilation ho hk hs hu hy hz.2 φ)) zero_le))


def labels (L : ℕ) (A : Finset Blk) := (polys (kids L A)).disjSum (kids L A)

def majorant (L : ℕ) (A : Finset Blk) (k : Finset Blk → ℝ) (d : ℝ) :=
  nact (Tch L) (cl (up (L := L))) (labels L A) (Ok (Tch L)) (weight k d)

include H hk ha hh hd hs hg hc in
theorem stretch_local (hz : IsPoly L 1 Z)
    (hf : ∀ X, paintCost (activityRadius c gbar) κ K w τ z X ≠ ⊤) :
    let h := activityRadius c gbar
    let k := fun X => (paintCost h κ K w τ z X).toReal
    let d := (ENNReal.ofReal ‖τ‖ * ENNReal.ofReal (CL*gbar^(1/4:ℝ))).toReal
    fieldNorm h r (T.stretch τ z Z) ≤ ENNReal.ofReal ((2:ℝ)^Z.card * majorant L (nb Z) k d Z) := by
  intro h k d
  let Q := ((labels L (nb Z)).powerset.filter (Conn (tch (Tch L) (cl (up (L := L)))))).filter
    (fun S => supp (cl (up (L := L))) S = Z)
  let F := term ho e D.cov M.P u K w Z τ z
  have he : T.stretch τ z Z = fun φ => ∑ S ∈ Q, F S φ := by
    funext φ
    rw [T.stretch_eq hz]
    simp only [F,term,dif_pos hz]; rfl
  have ht (S) (hS : S ∈ Q) := term_bound H hk ha hh T hd hs hg hc hz (mem_filter.mp hS).2 hf
  rw [he]
  refine (localCost_sum (F := F) Q (fun S hS => (ht S hS).1) h (some r)).trans ?_
  unfold majorant nact Extraction.act
  rw [mul_sum,ENNReal.ofReal_sum_of_nonneg]
  · exact sum_le_sum fun S hS => (ht S hS).2
  · intro S _
    refine mul_nonneg (by positivity) ?_
    split
    · exact prod_nonneg fun _ _ => cost_real (fun _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg _
    · exact le_rfl

end Joint
end
end ConformalPhi4.BMS
