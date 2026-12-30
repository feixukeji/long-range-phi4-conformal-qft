import ConformalPhi4.WardAttachments

/-! B9 with independent parameters for ordinary activities and the mark. -/
open Finset MeasureTheory Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Reblock Polymer Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk} {Z : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

def stretchFine (L : ℕ) (μ : Measure Sm) (g m : ℂ) (c ct : ℝ)
    (K w : ∀ X, Activity σ hσ X) (Z : Finset Blk) (z τ : ℂ)
    (φ : Field σ hσ (kids L Z)) :=
  𝒮 (up (L := L)) (Tch L) (Tch L) (kids L (nb Z))
    (fun a : Sm → ℂ => ∫ ζ, a ζ ∂μ)
    (fun l => singleWeight g m ct l φ)
    (fun X ζ => readSub (paint K w τ z) X (restrictSmooth σ hσ _ ζ + φ))
    (fun l ζ => τ * (singleWeight g m c l (restrictSmooth σ hσ _ ζ + φ) -
      singleWeight g m ct l φ)) Z

namespace StepLine
variable (T : StepLine M hL u K w y)

def stretchP (τ : ℂ) (l : Blk) : DoubleActivity σ hσ {l} :=
  fun ζ => (T.P l ζ).smul τ

def stretch (τ z : ℂ) : RemainderData σ hσ :=
  fluctuationFor L hL e D.cov M.P u.g u.m (fun X => (paint K w τ z X).shift) (T.stretchP τ)

theorem stretch_eq (hz : IsPoly L 1 Z) (τ z : ℂ) (φ : Field σ hσ Z) :
    T.stretch τ z Z φ =
    stretchFine L M.P u.g u.m ((D.C:E3 → ℝ) 0) (ctAt L e D.cov) K w Z z τ
      (shrinkField hL (scalingDimension e) (X := kids L Z)
        (fun _ h => (mem_kids hL (i := 0) hz.2).mp h) φ) := by
  have hu : ∀ x ∈ kids L Z, up (L := L) x ∈ Z :=
    fun _ h => (mem_kids hL (i := 0) hz.2).mp h
  unfold stretch fluctuationFor stretchFine fluctStep
  simp only [if_pos hz]
  congr 1
  · funext l
    unfold singleWeight
    by_cases hl : l ∈ kids L Z
    · rw [dif_pos (hu l hl),dif_pos hl]; rfl
    · rw [dif_neg (mt (mem_kids hL (i := 0) hz.2).mpr hl),dif_neg hl]
  · funext X ζ
    unfold readSub
    have he : (∀ x ∈ X, up (L := L) x ∈ Z) ↔ X ⊆ kids L Z :=
      ⟨fun h x hx => (mem_kids hL (i := 0) hz.2).mpr (h x hx),fun h x hx => hu x (h hx)⟩
    by_cases hx : X ⊆ kids L Z
    · rw [dif_pos (he.mpr hx),dif_pos hx,map_add,restrictField_restrictSmooth,restrict_shrink]; rfl
    · rw [dif_neg (mt he.mp hx),dif_neg hx]
  · funext l ζ
    unfold singleWeight
    by_cases hl : l ∈ kids L Z
    · rw [dif_pos (hu l hl),dif_pos hl,dif_pos hl,map_add,restrictField_restrictSmooth,restrict_shrink]
      simp only [stretchP, Activity.smul, T.localP _ (kids_level hL (i := 0) hz.2 l hl)]
      rfl
    · rw [dif_neg (mt (mem_kids hL (i := 0) hz.2).mpr hl),dif_neg hl,dif_neg hl,sub_self,mul_zero]

theorem stretch_one (z : ℂ) : T.stretch 1 z = fun X => (T.J z X).toFun := by
  rw [T.formula]
  unfold stretch
  have hk (X) : paint K w 1 z X = perturb K w z X := by
    have he : (K X).smul (1:ℂ) = K X := by
      cases K X
      simp only [Activity.smul,one_smul]
    unfold paint perturb
    rw [he]
  have hp : T.stretchP 1 = T.P := by
    funext l ζ
    change (T.P l ζ).smul (1:ℂ) = T.P l ζ
    cases T.P l ζ
    simp only [Activity.smul,one_smul]
  simp only [hk,hp]

variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hg : 0 < gbar)
  (hc : InCouplingRange A gbar (1/6) u.g u.m) (hh : 0 < activityRadius c gbar)
  (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (K X) ≠ ⊤)
  (hw : ∀ X, fieldNorm (activityRadius c gbar) κ (w X) ≠ ⊤)

include H hk ha hg hc hh hf hw

set_option maxHeartbeats 1000000 in
theorem stretch_entire (hz : IsPoly L 1 Z) (z : ℂ) :
    EntireJet 9 (fun τ => T.stretch τ z Z) := by
  have hy := kids_level hL (i := 0) hz.2
  let ct := ctAt L e D.cov
  let V := Field σ hσ (kids L Z)
  have hv (l) : Regular (fun φ : V => singleWeight u.g u.m ct l φ) := by
    by_cases hl : l ∈ kids L Z
    · exact singleWeight_regular _ _ _ hl (H.traceBound hk (i := 0) (by simpa using hy l hl) ha)
    · simp only [singleWeight,dif_neg hl]; exact Regular.const _
  let hu : ∀ x ∈ kids L Z, up (L := L) x ∈ Z :=
    fun _ h => (mem_kids hL (i := 0) hz.2).mp h
  let T₀ : Field σ hσ Z →L[ℝ] V := ⟨_,continuous_shrinkField hL hu (scalingDimension e)⟩
  suffices h : EntireJet 9 (stretchFine L M.P u.g u.m ((D.C:E3 → ℝ) 0) ct K w Z z) by
    rw [show (fun τ => T.stretch τ z Z) = fun τ =>
      stretchFine L M.P u.g u.m ((D.C:E3 → ℝ) 0) ct K w Z z τ ∘ T₀ from
        funext fun τ => funext (T.stretch_eq hz τ z)]
    exact h.pull T₀
  unfold stretchFine 𝒮 Extraction.act
  refine EntireJet.sum _ fun C hC => ?_
  have hu' : occ C ⊆ kids L Z := by
    intro x hx
    apply (mem_kids hL (i := 0) hz.2).mpr
    rw [← (mem_filter.mp hC).2]
    exact mem_supp_cl hx
  unfold wgt
  by_cases ho : Ok (Tch L) C
  · simp only [if_pos ho,Pi.mul_apply,Finset.prod_apply,prod_mul_distrib,prod_const]
    have hi := H.entire_product K w hk ha hg hc hh hy hL.pos hf hw hu' ho ct z
    simp only [productAt,mul_left_comm (_ ^ C.toRight.card : ℂ)] at hi
    exact hi.mul (Regular.prod _ (fun l _ => hv l)).fixed
  · simp only [if_neg ho]; exact EntireJet.fixed contDiff_const

end StepLine
end
end ConformalPhi4.BMS
