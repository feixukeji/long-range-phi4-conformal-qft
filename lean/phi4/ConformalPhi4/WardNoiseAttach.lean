import ConformalPhi4.WardNoiseSlope

/-! On an anchored perturbation the source density may be moved from
the marked factor to the integrand of the difference. -/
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

def sourceFine (L : ℕ) (μ : Measure Sm) (r : Sm → ℝ) (g m : ℂ) (c ct : ℝ)
    (K w : ∀ X, Activity σ hσ X) (Z : Finset Blk) (φ : Field σ hσ (kids L Z)) :=
  𝒮 (up (L := L)) (Tch L) (Tch L) (kids L (nb Z))
    (fun a : Sm → ℂ => ∫ ζ, a ζ ∂μ)
    (fun l => singleWeight g m ct l φ)
    (fun X ζ => readSub (perturb K w (1+(r ζ:ℂ))) X (restrictSmooth σ hσ _ ζ + φ))
    (fun l ζ => singleWeight g m c l (restrictSmooth σ hσ _ ζ + φ) - singleWeight g m ct l φ) Z

include hy hS in
lemma at_noise (hl : 0 < L) (K : ∀ X, Activity σ hσ X) (z : ℂ) (φ : Field σ hσ Y) (a : ℂ) :
    let f := fun z => (∏ X ∈ S.toLeft, readSub (perturb K w z) X φ) * a
    f (1+z) = f 1 + (z*f 1 - z*f 0) := by
  intro f
  have hline : LineAt y (-z) (1+z) (perturb K w (1+z)) (perturb K w 0) (perturb K w 1) := by
    intro X ψ
    change Ins.Comb _ _ _ (K X ψ + (1+z)*w X ψ) (K X ψ + 0*w X ψ) (K X ψ + 1*w X ψ)
    exact ⟨fun _ => by ring,fun hn => by simp [hy X hn]⟩
  have ht : Ins.Comb True (-z) (1+z) (f (1+z)) (f 0) (f 1) :=
    (Ins.Comb.prod_affine (tch_refl hl) hS.1 (by ring)
      (hline.read φ) (fun _ => trivial)).mul_right _
  rw [ht.1 trivial]; ring

lemma integral_split {r : Sm → ℝ} {U V W : Sm → ℂ}
    (hu : Integrable U M.P) (hv : Integrable (fun ζ => (r ζ:ℂ)*U ζ) M.P)
    (hw : Integrable (fun ζ => (r ζ:ℂ)*V ζ) M.P)
    (he : ∀ ζ, W ζ = U ζ + ((r ζ:ℂ)*U ζ - (r ζ:ℂ)*V ζ)) (a : ℂ) :
    (∫ ζ, W ζ ∂M.P)*a = (∫ ζ, U ζ ∂M.P)*a +
      ((∫ ζ, (r ζ:ℂ)*U ζ ∂M.P)*a - (∫ ζ, (r ζ:ℂ)*V ζ ∂M.P)*a) := by
  rw [funext he]
  erw [integral_add hu (hv.sub hw),integral_sub hv hw,add_mul,sub_mul]

include H hk ha hh hc H' hr hg hz hK hw hy hF hW in
theorem sourceFine_eq (ho : Odd L) (ct : ℝ) (φ : Field σ hσ (kids L Z)) :
    let f := fun r z => onFine L M.P r u.g u.m ((D.C:E3 → ℝ) 0) ct (perturb K w z) Z φ
    sourceFine L M.P r u.g u.m ((D.C:E3 → ℝ) 0) ct K w Z φ =
      f (fun _ => 1) 1 + (f r 1 - f r 0) := by
  intro f
  unfold f sourceFine onFine 𝒮 Extraction.act
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hsub := fine_subset ho hz (mem_filter.mp hS).2
  have hY := kids_level ho (i := 0) hz.2
  unfold wgt
  split_ifs with h
  swap
  · ring
  simp only [Pi.mul_apply,prod_apply,Complex.ofReal_one,one_mul]
  have hfin := perturb_finite hK hw hF hW ho.pos
  have h₀ := (H.compatible_regular hk ha hg hc hY hh (perturb K w 1)
    (fun X _ => hfin 1 X) (r := fun _ => 1) measurable_const
    (by simp only [abs_one,one_mul]; exact H.largeReg_double hk hY ha) hsub ho.pos h ct).1 φ
  have h₁ (z) := (H.compatible_regular hk ha hg hc hY hh (perturb K w z)
    (fun X _ => hfin z X) hr.meas (hr.local H' hk ha hY) hsub ho.pos h ct).1 φ
  simp only [Complex.ofReal_one,one_mul] at h₀
  simp only [mul_assoc] at h₁
  refine integral_split h₀ (h₁ 1) (h₁ 0) (fun ζ => ?_) _
  exact at_noise h hy ho.pos K (r ζ) _ _

end
end ConformalPhi4.BMS.Joint
