import ConformalPhi4.WardEntire

/-! Count ordinary factors in one compatible integral before applying the Cauchy estimate. -/

open Finset MeasureTheory Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Reblock Classical

variable {ι : Type*}

lemma colour_product [DecidableEq ι] (S : Finset ι) (k w : ι → ℂ) (τ z : ℂ) :
    ∏ i ∈ S, (τ*k i + z*w i) =
      ∑ T ∈ S.powerset, (τ^T.card * z^(S \ T).card) *
        ∏ i ∈ S, (if i ∈ T then k i else w i) := by
  rw [prod_add]
  refine sum_congr rfl fun T hT => ?_
  have ht := mem_powerset.mp hT
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    ← prod_sdiff ht (f := fun i => if i ∈ T then k i else w i)]
  rw [prod_congr (rfl : T = T) (fun i hi =>
    if_pos hi : ∀ i ∈ T, (if i ∈ T then k i else w i) = k i)]
  have he : (∏ i ∈ S \ T, if i ∈ T then k i else w i) = ∏ i ∈ S \ T, w i :=
    prod_congr rfl fun _ hi => if_neg (mem_sdiff.mp hi).2
  rw [he]; ring

variable {σ L : ℕ} {hσ : 2 ≤ σ} {Y : Finset Blk}
  (K w : ∀ X, Activity σ hσ X)

def colour (T : Finset (Finset Blk)) (X : Finset Blk) : Activity σ hσ X :=
  if X ∈ T then K X else w X

def paint (τ z : ℂ) (X : Finset Blk) : Activity σ hσ X :=
  ((K X).smul τ).add ((w X).smul z)

def productAt (C : Finset (Finset Blk ⊕ Blk)) (g m : ℂ) (c ct : ℝ)
    (φ : Field σ hσ Y) (ζ : Sm) :=
  let ψ := restrictSmooth σ hσ Y ζ + φ
  (∏ X ∈ C.toLeft, readSub K X ψ) *
    ∏ l ∈ C.toRight, (singleWeight g m c l ψ - singleWeight g m ct l φ)

def price (C : Finset (Finset Blk ⊕ Blk)) (T : Finset (Finset Blk)) (z τ : ℂ) :=
  τ^C.toRight.card * (τ^T.card * z^(C.toLeft \ T).card)

theorem colour_expansion (C : Finset (Finset Blk ⊕ Blk)) (g m : ℂ) (c ct : ℝ)
    (φ : Field σ hσ Y) (ζ : Sm) (τ z : ℂ) :
    τ^C.toRight.card * productAt (paint K w τ z) C g m c ct φ ζ =
      ∑ T ∈ C.toLeft.powerset, price C T z τ * productAt (colour K w T) C g m c ct φ ζ := by
  let ψ := restrictSmooth σ hσ Y ζ + φ
  have he (X) : readSub (paint K w τ z) X ψ = τ*readSub K X ψ + z*readSub w X ψ := by
    unfold readSub; split
    · rfl
    · ring
  have hv (T X) : (if X ∈ T then readSub K X ψ else readSub w X ψ) =
      readSub (colour K w T) X ψ := by
    unfold readSub colour; split_ifs <;> rfl
  dsimp only [productAt]
  unfold ψ at he hv
  simp_rw [he]
  rw [colour_product,sum_mul,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  simp_rw [hv]; unfold price; ring

variable {g m : ℂ} {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

theorem LocalEstimates.entire_product
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hg : 0 < gbar)
    (hc : InCouplingRange A gbar (1/6) g m) (hh : 0 < activityRadius c gbar)
    (hy : ∀ y ∈ Y, y.lev = 0) (hL : 0 < L)
    (hf : ∀ X, fieldNorm (activityRadius c gbar) κ (K X) ≠ ⊤)
    (hw : ∀ X, fieldNorm (activityRadius c gbar) κ (w X) ≠ ⊤)
    {C : Finset (Finset Blk ⊕ Blk)} (hu : occ C ⊆ Y) (ho : Ok (Tch L) C)
    (ct : ℝ) (z : ℂ) :
    EntireJet 9 (fun τ (φ : Field σ hσ Y) =>
      ∫ ζ, τ^C.toRight.card * productAt (paint K w τ z) C g m ((D.C:E3 → ℝ) 0) ct φ ζ ∂M.P) := by
  let f := fun T (φ : Field σ hσ Y) => productAt (colour K w T) C g m ((D.C:E3 → ℝ) 0) ct φ
  have hi (T) : RegularIntegral M.P (f T) := by
    have hb (X) : fieldNorm (activityRadius c gbar) κ (colour K w T X) ≠ ⊤ := by
      unfold colour; split <;> first | exact hf X | exact hw X
    have h := H.compatible_regular hk ha hg hc hy hh (colour K w T) (fun X _ => hb X)
      (r := fun _ => 1) measurable_const
      (by simp only [abs_one,one_mul]; exact H.largeReg_double hk hy ha) hu hL ho ct
    simp only [Complex.ofReal_one,one_mul] at h
    exact h
  have he (τ : ℂ) (φ : Field σ hσ Y) :
      (∫ ζ, τ^C.toRight.card * productAt (paint K w τ z) C g m ((D.C:E3 → ℝ) 0) ct φ ζ ∂M.P) =
      ∑ T ∈ C.toLeft.powerset, price C T z τ * ∫ ζ, f T φ ζ ∂M.P := by
    simp_rw [colour_expansion]
    rw [integral_finsetSum _ (fun T _ => ((hi T).1 φ).const_mul _)]
    simp_rw [integral_const_mul]
  simp_rw [he]
  refine EntireJet.sum _ fun T _ => (EntireJet.scalar (a := price C T z) ?_).mul (hi T).2.fixed
  unfold price; fun_prop

end
end ConformalPhi4.BMS
