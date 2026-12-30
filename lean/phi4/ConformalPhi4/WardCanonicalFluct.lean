import ConformalPhi4.WardCompatible

/-! §3.1. The finite connected fluctuation formula on the canonical field space. -/

open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Polymer Reblock Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {Y Z : Finset Blk} {g m : ℂ}

def onFine (L : ℕ) (μ : Measure Sm) (r : Sm → ℝ) (g m : ℂ) (c ct : ℝ)
    (K : ∀ X, Activity σ hσ X) (Z : Finset Blk) (φ : Field σ hσ (kids L Z)) :=
  𝒮 (up (L := L)) (Tch L) (Tch L) (kids L (nb Z))
    (fun a : Sm → ℂ => ∫ ζ, (r ζ : ℂ) * a ζ ∂μ)
    (fun l => singleWeight g m ct l φ)
    (fun X ζ => readSub K X (restrictSmooth σ hσ _ ζ + φ))
    (fun l ζ => singleWeight g m c l (restrictSmooth σ hσ _ ζ + φ) - singleWeight g m ct l φ) Z

variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

lemma supported_finite {K : ∀ X, Activity σ hσ X} (hL : 1 ≤ L)
    (hs : SupportedOnPolymers L 0 (fun X => K X)) {h : ℝ}
    (hf : globalFieldNorm L 0 0 h κ (fun X => K X) ≠ ⊤) (X : Finset Blk) :
    fieldNorm h κ (K X) ≠ ⊤ := by
  by_cases hx : IsPoly L 0 X
  · exact ne_top_of_le_ne_top hf (le_polymerNorm hL le_rfl hx _)
  have he : (K X).toFun = fun _ => 0 := funext (hs _ hx)
  rw [he]; simp [fieldNorm]

set_option maxHeartbeats 1000000 in
theorem LocalEstimates.onFine_regular
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hL : Odd L) (hz : IsPoly L 1 Z)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hg : 0 < gbar)
    (hc : InCouplingRange A gbar (1/6) g m) (hh : 0 < activityRadius c gbar)
    (K : ∀ X, Activity σ hσ X)
    (hK : ∀ X, fieldNorm (activityRadius c gbar) κ (K X) ≠ ⊤)
    {r : Sm → ℝ} (hm : Measurable r)
    (hr : Integrable (fun ζ => |r ζ| * largeReg (2*κ) (restrictSmooth σ hσ (kids L Z) ζ)) M.P)
    (ct : ℝ) : Regular (onFine L M.P r g m ((D.C:E3 → ℝ) 0) ct K Z) := by
  have hy := kids_level hL (i := 0) hz.2
  have hv (l) : Regular (fun φ : Field σ hσ (kids L Z) => singleWeight g m ct l φ) := by
    by_cases hl : l ∈ kids L Z
    · exact singleWeight_regular g m ct hl (H.traceBound hk (i := 0) (by simpa using hy l hl) ha)
    · simp only [singleWeight,dif_neg hl]; exact Regular.const _
  unfold onFine 𝒮 Extraction.act
  refine Regular.sum _ fun C hC => ?_
  have hu : occ C ⊆ kids L Z := by
    intro x hx
    apply (mem_kids hL (i := 0) hz.2).mpr
    rw [← (mem_filter.mp hC).2]
    exact mem_supp_cl hx
  unfold wgt
  by_cases ho : Ok (Tch L) C
  · simp only [if_pos ho,Pi.mul_apply,Finset.prod_apply]
    refine Regular.mul ?_ (Regular.prod _ fun l _ => hv l)
    have hi := H.compatible_regular hk ha hg hc hy hh K (fun X _ => hK X) hm hr hu hL.pos ho ct
    simpa only [mul_assoc] using hi.2
  · simp only [if_neg ho]; exact Regular.const _

def ctAt (L : ℕ) (e : ℝ) (D : Cov) := (L:ℝ)^(-(2*scalingDimension e)) * D.Cp 0

def IsLocalP (L : ℕ) (e : ℝ) (D : Cov) (g m : ℂ) (P : ∀ l : Blk, DoubleActivity σ hσ {l}) :=
  ∀ l : Blk, l.lev = 0 → ∀ ζ φ, P l ζ φ = localP g m (D.C 0) (ctAt L e D) ζ φ

lemma restrict_shrink (hL : Odd L) (d : ℝ) {X : Finset Blk} (h : X ⊆ Y)
    (hu : ∀ x ∈ Y, up (L := L) x ∈ Z) (φ : Field σ hσ Z) :
    restrictField h (shrinkField hL d hu φ) =
      shrinkField hL d (fun x hx => hu x (h hx)) φ := rfl

set_option maxHeartbeats 1000000 in
theorem fluctuationFor_onFine (hL : Odd L) (hz : IsPoly L 1 Z)
    (K : ∀ X, Activity σ hσ X) {P : ∀ l : Blk, DoubleActivity σ hσ {l}}
    (hP : IsLocalP L e D.cov g m P) (φ : Field σ hσ Z) :
    fluctuationFor L hL e D.cov M.P g m (fun X => (K X).shift) P Z φ =
    onFine L M.P (fun _ => 1) g m ((D.C:E3 → ℝ) 0) (ctAt L e D.cov) K Z
      (shrinkField hL (scalingDimension e) (fun _ h => (mem_kids hL (i := 0) hz.2).mp h) φ) := by
  have hu : ∀ x ∈ kids L Z, up (L := L) x ∈ Z :=
    fun _ h => (mem_kids hL (i := 0) hz.2).mp h
  unfold fluctuationFor onFine fluctStep
  simp only [if_pos hz,Complex.ofReal_one,one_mul]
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
    · rw [dif_pos (hu l hl),hP _ (kids_level hL (i := 0) hz.2 l hl),dif_pos hl,dif_pos hl,
        map_add,restrictField_restrictSmooth,restrict_shrink]
      rfl
    · rw [dif_neg (mt (mem_kids hL (i := 0) hz.2).mpr hl),dif_neg hl,dif_neg hl,sub_self]

namespace LocalEstimates
variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')

include H hk ha

theorem exists_localP (g m : ℂ) : ∃ P : ∀ l : Blk, DoubleActivity σ hσ {l},
    IsLocalP L e D.cov g m P ∧
    ∀ l : Blk, l.lev = 0 → ∀ φ : Field σ hσ {l},
      Measurable (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ) := by
  have ht (l : Blk) : TraceBound σ hσ {l} := H.traceBound hk (i := l.lev) (by simp) ha
  let u := fun l => ((ht l).potential_regular MeasurableSet.univ g m ((D.C:E3 → ℝ) 0)).neg.exp
  let v := fun l => ((ht l).potential_regular MeasurableSet.univ g m (ctAt L e D.cov)).neg.exp
  let P := fun l ζ => (((u l).shift ζ).sub (v l)).choose
  have he (l : Blk) (ζ φ : Field σ hσ {l}) :
      P l ζ φ = localP g m ((D.C:E3 → ℝ) 0) (ctAt L e D.cov) ζ φ :=
    congrFun (((u l).shift ζ).sub (v l)).choose_spec φ
  refine ⟨P,fun l _ => he l, fun l _ φ => ?_⟩
  have h₁ := (u l).choose.shift_measurable φ
  simp only [Activity.shift,(u l).choose_spec] at h₁
  simp only [he,localP]
  exact h₁.sub measurable_const

theorem fluctuation_regular (hL : Odd L) (hd : 0 ≤ scalingDimension e)
    (hg : 0 < gbar) (hc : InCouplingRange A gbar (1/6) g m)
    (hh : 0 < activityRadius c gbar) (K : ∀ X, Activity σ hσ X)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => K X) ≠ ⊤)
    {P : ∀ l : Blk, DoubleActivity σ hσ {l}} (hP : IsLocalP L e D.cov g m P)
    (Z : Finset Blk) :
    Regular (fluctuationFor L hL e D.cov M.P g m (fun X => (K X).shift) P Z) := by
  by_cases hz : IsPoly L 1 Z
  · rw [funext (fluctuationFor_onFine (M := M) hL hz K hP)]
    have hi := H.largeReg_double hk (kids_level hL (i := 0) hz.2) ha
    have h₁ := H.onFine_regular hL hz hk ha hg hc hh K
      (supported_finite hL.pos hs hf) (r := fun _ => 1) measurable_const
      (by simp only [abs_one,one_mul]; exact hi) (ctAt L e D.cov)
    exact h₁.shrink hL _ _ hd
  · rw [show fluctuationFor L hL e D.cov M.P g m (fun X => (K X).shift) P Z =
        fun _ => 0 from funext (fluctuationFor_supported _ _ _ _ _ _ _ _ _ Z hz)]
    exact Regular.const _

end LocalEstimates
end
end ConformalPhi4.BMS
