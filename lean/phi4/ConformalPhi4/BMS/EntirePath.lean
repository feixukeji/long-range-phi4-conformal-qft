import ConformalPhi4.BMS.EntireAverage

/-! 混合方向上的辅助参数整性。有限体积的每个相容族分别插值，
进而通过局部抽取和真空归一。 -/

open MeasureTheory Finset
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical Joint Reblock Polymer Extraction StepReg
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk} {S : Finset Label}
    {K₁ ε r h κ α : ℝ} {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    {u : StepInput σ hσ}
local notation "V" => Field σ hσ Z

def inputAt (ho : Odd L) (ε : ℝ) (D : Cov) (u : StepInput σ hσ)
    (z : ℂ) (φ : V) (X : Finset Blk) (ζ : Sm) :=
  if hx : ∀ x ∈ X, up (L := L) x ∈ Z then
    activity L ε D u z X (restrictSmooth σ hσ X ζ) (shrinkField ho (scalingDimension ε) hx φ)
  else 0

def singleAt (ho : Odd L) (ε : ℝ) (D : Cov) (u : StepInput σ hσ)
    (z : ℂ) (φ : V) (l : Blk) (ζ : Sm) :=
  if hx : up (L := L) l ∈ Z then
    single u.g u.m (D.C 0) (ctAt L ε D) z (restrictSmooth σ hσ {l} ζ)
      (shrinkField ho (scalingDimension ε) (X := {l})
        (fun _ hy => (mem_singleton.mp hy).symm ▸ hx) φ)
  else 0

def integralProduct (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm)
    (u : StepInput σ hσ) (S : Finset Label) (z : ℂ) (φ : V) :=
  ∫ ζ, (∏ X ∈ S.toLeft, inputAt ho ε D u z φ X ζ) *
    (∏ l ∈ S.toRight, singleAt ho ε D u z φ l ζ) ∂P

variable (ho : Odd L) (hs : 4 ≤ σ) (hr : 0 < r) (hh : 0 < h) (hk : 0 < κ)
    (had : ∀ z : ℂ, ‖z‖ < r →
      ∃ K : ∀ X, DoubleActivity n σ hσ X, ∃ P : ∀ l : Blk, DoubleActivity n σ hσ {l},
        Fluct.data K P = factors L ε D.cov u z ∧ Fluct.Admissible L h κ α K P)
    (hi : ∀ Y : Finset Blk, (∀ x ∈ Y, x.lev = 0) →
      Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ Y ζ)) M.P)

include ho hs hr hh hk had hi in
lemma integralProduct_entire (hz : IsPoly L 1 Z) (hc : Ok (Tch L) S) :
    EntireJet n (integralProduct (Z := Z) ho ε D.cov M.P u S) := by
  by_cases he : ∀ x ∈ occ S, up (L := L) x ∈ Z
  swap
  · suffices integralProduct (Z := Z) ho ε D.cov M.P u S = fun _ _ => (0:ℂ) by
      rw [this]; exact EntireJet.fixed contDiff_const
    push Not at he
    obtain ⟨x,hx,hx'⟩ := he
    funext z φ
    unfold integralProduct
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun ζ => ?_
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨X,hX,hx⟩ := mem_U.mp hx
      exact mul_eq_zero.mpr (Or.inl (prod_eq_zero hX (dif_neg fun h => hx' (h _ hx))))
    · exact mul_eq_zero.mpr (Or.inr (prod_eq_zero hx (dif_neg hx')))
  have hy (x) (hx : x ∈ occ S) : x.lev = 0 :=
    Nat.succ.inj (hz.2 _ (he x hx))
  let T : V →L[ℝ] Field σ hσ (occ S) :=
    ⟨shrinkField ho (scalingDimension ε) he,continuous_shrinkField ho he _⟩
  have hprod (z : ℂ) (φ : V) (ζ : Sm) :
      (∏ X ∈ S.toLeft, inputAt ho ε D.cov u z φ X ζ) *
        (∏ l ∈ S.toRight, singleAt ho ε D.cov u z φ l ζ) =
          liftedSample L ε D.cov u S z ζ (T φ) := by
    unfold liftedSample pieces
    conv_rhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
    rw [prod_disjSum]
    refine congrArg₂ (· * ·) (prod_congr rfl fun X hx => ?_) (prod_congr rfl fun l hl => ?_)
    · have hsub : site (.inl X) ⊆ occ S := subset_site (mem_toLeft.mp hx)
      have hX : ∀ x ∈ X, up (L := L) x ∈ Z := fun x h => he _ (hsub h)
      rw [piece,dif_pos hsub,inputAt,dif_pos hX]
      rfl
    · have hsub : site (.inr l) ⊆ occ S := subset_site (mem_toRight.mp hl)
      rw [piece,dif_pos hsub,singleAt,dif_pos (he l (mem_union_right _ hl))]
      rfl
  unfold integralProduct
  simp_rw [hprod]
  exact (sample_entire ho hs hr hh hk had hc hy (hi _ hy)).pull T

lemma base_smooth (ho : Odd L) (hs : 4 ≤ σ) (he : 0 ≤ scalingDimension ε)
    (n : ℕ) (D : Cov) (g m : ℂ) (x : Blk) :
    ContDiff ℝ n (fun φ : V => fineWeight ho ε D g m φ x) := by
  by_cases hx : up (L := L) x ∈ Z
  · simp only [fineWeight,dif_pos hx]
    exact ((potential_reg n (trace_bound_uniform hs) _ _ _).neg.exp.shrink ho he _).smooth
  · simp only [fineWeight,dif_neg hx]; exact contDiff_const

include ho hs hr hh hk had hi in
lemma fluct_entire (he : 0 ≤ scalingDimension ε) (hz : IsPoly L 1 Z) (Y : Finset Blk) :
    EntireJet n (fun z (φ : V) => fluctStep L M.P (kids L (nb Z))
      (fineWeight ho ε D.cov u.g u.m φ) (inputAt ho ε D.cov u z φ)
      (singleAt ho ε D.cov u z φ) Y) := by
  unfold fluctStep 𝒮 Extraction.act
  refine EntireJet.sum _ fun S _ => ?_
  by_cases hc : Ok (Tch L) S
  · simp only [wgt,if_pos hc,Pi.mul_apply,Finset.prod_apply,Extraction.wt]
    refine (integralProduct_entire ho hs hr hh hk had hi hz hc).mul ?_
    exact EntireJet.prod _ fun x _ => EntireJet.fixed (base_smooth ho hs he n _ _ _ x)
  · simp only [wgt,if_neg hc]
    exact EntireJet.fixed contDiff_const

private lemma extract_entire (n L : ℕ) (Λ : Finset Blk) (v : Blk → V → ℂ)
    (k : Finset Blk → ℂ → V → ℂ) (f : Finset Blk → Blk → ℂ → V → ℂ) (e : ℂ → Blk → ℂ)
    (hv : ∀ l, ContDiff ℝ n (v l)) (hf : ∀ W l, EntireJet n (f W l))
    (he : ∀ l, Differentiable ℂ (fun z => e z l)) (hk : ∀ Y, EntireJet n (k Y)) :
    EntireJet n (fun z (φ : V) => extractStep L Λ (fun l => v l φ) (fun Y => k Y z φ)
      (fun W l => f W l z φ) (e z) Z) := by
  simp only [extractStep,extr,Extraction.act]
  have hu : Differentiable ℂ (fun z => (∏ l ∈ Z, Complex.exp (e z l))⁻¹) :=
    (Differentiable.fun_finsetProd fun l _ => (he l).cexp).inv
      (fun z => prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
  refine (EntireJet.scalar hu).mul (EntireJet.sum _ fun C _ => ?_)
  unfold Extraction.term
  by_cases hC : Valid (Tch L) C
  · simp only [if_pos hC,Kt,Jp,Extraction.act,newW,Extraction.wt]
    refine ((EntireJet.prod _ fun l _ => (EntireJet.fixed (hv l)).mul
      (EntireJet.prod _ fun W _ => (hf W l).exp)).mul (EntireJet.prod _ fun Y _ => ?_)).mul
      (EntireJet.prod _ fun W _ => (EntireJet.prod _ fun l _ => ?_).sub
        (EntireJet.fixed contDiff_const))
    · exact (hk Y).sub ((EntireJet.prod _ fun l _ => EntireJet.fixed (hv l)).mul
        (EntireJet.sum _ fun _ _ => EntireJet.prod _ fun W _ =>
          (EntireJet.prod _ fun l _ => (hf W l).exp).sub (EntireJet.fixed contDiff_const)))
    · have h := ((EntireJet.fixed (u := fun _ : V => (-1:ℂ)) contDiff_const).mul (hf W l)).exp
      simpa only [neg_one_mul] using h
  · simp only [if_neg hC]
    exact EntireJet.fixed contDiff_const

include ho hs hr hh hk had hi in
theorem path_entire (he : 0 ≤ scalingDimension ε) (hz : IsPoly L 1 Z) :
    EntireJet n (fun z => path L ho ε D.cov M.P u z Z) := by
  let Λ := kids L (nb Z)
  let v := fun l (φ : V) => blockedWeight L Λ (fineWeight ho ε D.cov u.g u.m φ) l
  let k := fun Y z (φ : V) => fluctStep L M.P Λ (fineWeight ho ε D.cov u.g u.m φ)
    (inputAt ho ε D.cov u z φ) (singleAt ho ε D.cov u z φ) Y
  let f := fun W l z (φ : V) => if h : l ∈ Z then
    counter L ε D.cov M.P u z W (restrictField (singleton_subset_iff.mpr h) φ) else 0
  let e := fun z l => ∑ W ∈ sm L l, vacuum L ε D.cov M.P u z W l
  have eq : (fun z => path L ho ε D.cov M.P u z Z) =
      fun z (φ : V) => extractStep L (nb Z) (fun l => v l φ) (fun Y => k Y z φ)
        (fun W l => f W l z φ) (e z) Z := by
    funext z φ
    simp only [path,if_pos hz,finiteStep,image_kids ho (i := 0) (nb_lev hz.2),extractStep]
    rfl
  rw [eq]
  refine extract_entire n L (nb Z) v k f e ?_ ?_ ?_
    (fluct_entire ho hs hr hh hk had hi he hz)
  · intro l
    unfold v blockedWeight Extraction.wt
    exact Fluct.smooth_prod _ _ fun x _ => base_smooth ho hs he n _ _ _ x
  · intro W l
    by_cases hl : l ∈ Z
    · simp only [f,dif_pos hl,counter]
      have hQ := (extractQ_reg n (trace_bound_uniform (hσ := hσ) hs) D ho.pos
        (((L:ℝ)^ε:ℝ)*u.g) W).restrict
        (singleton_subset_iff.mpr hl)
      have hR := (extractR_reg n (trace_bound_uniform (hσ := hσ) hs) ho (scalingDimension ε) W
        (stepRCoef L ε D.cov M.P u)).restrict (singleton_subset_iff.mpr hl)
      exact ((EntireJet.scalar (a := fun z => z^2) (by fun_prop)).mul (EntireJet.fixed hQ.smooth)).add
        ((EntireJet.scalar (a := fun z => z^3) (by fun_prop)).mul (EntireJet.fixed hR.smooth))
    · simp only [f,dif_neg hl]; exact EntireJet.fixed contDiff_const
  · intro l
    unfold e vacuum
    fun_prop

end
end ConformalPhi4.BMS.Order.Interpolation
