import ConformalPhi4.WardNoiseAttach
import ConformalPhi4.WardNoiseExtract
import ConformalPhi4.WardLocalCorner

/-! Locality at intermediate supports of the general weighted corner. -/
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

def bias (ho : Odd L) (e : ℝ) (K w : ∀ X, Activity σ hσ X)
    (r : Sm → ℝ) (φ : Field σ hσ Z) (X : Finset Blk) (ζ : Sm) :=
  fineActivity ho e (perturb K w (1+(r ζ:ℂ))) φ X ζ

include hz in
lemma inside_poly (ho : Odd L) (φ : Field σ hσ Z) (hx : X ⊆ Z)
    (hX : IsPoly L 1 X) (r : Sm → ℝ) :
    let ψ := shrinkField ho (scalingDimension e) (X := kids L X)
      (fun _ h => (mem_kids ho (i := 0) hX.2).mp h) (restrictField hx φ)
    fluctStep L M.P (kids L (nb Z)) (fineWeight ho e D.cov u.g u.m φ)
        (bias ho e K w r φ) (fineDifference ho e D.cov u.g u.m φ) X =
      sourceFine L M.P r u.g u.m ((D.C:E3 → ℝ) 0) (ctAt L e D.cov) K w X ψ := by
  intro ψ
  have hu (x) (h : up (L := L) x ∈ X) := (mem_kids ho (i := 0) hX.2).mpr h
  unfold sourceFine
  refine fluctuation_local ho (nb_lev hz.2) (hx.trans (self_nb _)) M.P ?_ ?_ ?_
  · intro x h
    rw [fineWeight,dif_pos (hx h),singleWeight,dif_pos (hu x h)]
    rfl
  · intro Y hY
    have hs : Y ⊆ kids L X := fun x h => hu x (hY x h)
    funext ζ
    rw [bias,fineActivity,dif_pos (fun x h => hx (hY x h)),readSub,dif_pos hs,map_add,
      restrictField_restrictSmooth]
    rfl
  · intro x h
    funext ζ
    rw [fineDifference,dif_pos (hx h),singleWeight,dif_pos (hu x h),singleWeight,dif_pos (hu x h),
      map_add,restrictField_restrictSmooth]
    rfl

include H hk ha hh T hc H' hr hg hK hw hy hF hW hz in
theorem noise_inside (φ : Field σ hσ Z) (hx : X ⊆ Z) :
    fluctStep L M.P (kids L (nb Z)) (fineWeight ho e D.cov u.g u.m φ)
        (bias ho e K w r φ) (fineDifference ho e D.cov u.g u.m φ) X =
      T.J 1 X (restrictField hx φ) + slope ho e D.cov M.P u K w r X (restrictField hx φ) := by
  by_cases hX : IsPoly L 1 X
  · rw [inside_poly hz ho φ hx hX,sourceFine_eq H hk ha hh hc H' hr hg hX hK hw hy hF hW ho,
      congrFun (T.formula 1) X,fluctuationFor_onFine ho hX _ T.localP]
    simp only [slope,along,Pi.sub_apply,as_fine hX]
  · have hs := slope_support (ho := ho) (u := u) (M := M) (K := K) (w := w) r
    rw [show T.J 1 X _ = 0 from T.support 1 X hX (restrictField hx φ),hs _ hX _,add_zero]
    refine fluctuation_disconnected ho _ _ _ _ _ ?_ (fun h => hX ⟨h,fun _ hm => hz.2 _ (hx hm)⟩)
    intro Y hn
    funext ζ
    unfold bias fineActivity
    split
    · exact perturb_supported hK hw _ Y (fun h => hn h.1) _
    · rfl

include H hk ha hh T hc H' hr hg hK hw hy hF hW hz in
theorem noisy_finite (φ : Field σ hσ Z) :
    let F₀ := stepF₀ L e D.cov M.P u
    let F₁ := stepF₁ L e D.cov M.P u
    let V := slope ho e D.cov M.P u K w r
    push L e D.cov M.P u (T.J 1) V 1 Z φ =
      finiteStep L M.P (nb Z) (fineWeight ho e D.cov u.g u.m φ)
        (bias ho e K w r φ) (fineDifference ho e D.cov u.g u.m φ)
        (fun W l => if hl : l ∈ Z then F₀ W l + F₁ W l (restrictField (singleton_subset_iff.mpr hl) φ)
          else 0) (fun l => ∑ W ∈ sm L l, F₀ W l) Z := by
  intro F₀ F₁ V
  rw [push,post,if_pos hz,finiteStep]
  rw [image_kids ho (i := 0) (nb_lev hz.2),blocked_fineWeight ho e D.cov u.g u.m hz.2 φ]
  symm
  refine extractStep_local _ _ _ _ _ fun X hx => ?_
  rw [dif_pos hx,one_mul]
  exact noise_inside H hk ha hh T hc H' hr hg hz hK hw hy hF hW φ hx

end
end ConformalPhi4.BMS.Joint
