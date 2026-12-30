import ConformalPhi4.WardWickCorrection

/-! The integrated one-block error in the reference norm. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {K₁ e : ℝ} {D : CovarianceData K₁ σ L e}
  {X : Finset Blk} {h t κ : ℝ}
open Projection Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos) (j : Power)
  (B : TraceBound σ hσ X) {Z : Finset Blk} (ho : Odd L)
  (hu : ∀ x ∈ X, up (L := L) x ∈ Z)
local notation "VX" => Field σ hσ X
variable {K₀ Kv CL A κ' c G gbar p : ℝ} {M : FluctuationLaw D}
  (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 < κ') (hg : 0 < gbar) (hc : 0 < c)
  (hl : 0 < L) (hx : IsPoly L 0 X) (h8 : X.card ≤ 8)
  {g m : ℂ} (hgm : InCouplingRange A gbar (1/6) g m)

def weight (g m : ℂ) (v : ℝ) (φ : VX) := Complex.exp (-potential Set.univ g m v φ)

def rest (M : FluctuationLaw D) (w : Activity σ hσ X)
    (x : X) (z : E3) (j : Power) (g m : ℂ) (φ : VX) :=
  meanMark M.P w φ - mark x z j g m (ctAt L e D.cov) φ

variable {K' CL' G' : ℝ}
  (H' : LocalEstimates K₁ K' Kv CL' A (4*κ) (2*κ') c (1/8) G' σ L hσ e gbar 0 D M)
  {w : Activity σ hσ X} (hw : w.toFun = mark x z j g m ((D.C : E3 → ℝ) 0))
  (hp : fluctNorm (referenceRadius L e) κ (fluctuationStrength L e κ')
    (diff (X := X) (hσ := hσ) (weight g m ((D.C : E3 → ℝ) 0))
      (weight g m (ctAt L e D.cov))) ≤ ENNReal.ofReal (CL*gbar))

include hz hw in
lemma rest_eq (hi : ∀ φ, Integrable (fun ζ => w (restrictSmooth σ hσ X ζ + φ)) M.P) :
    rest M w x z j g m = fun φ => ∫ ζ, correction (poly x z j ((D.C : E3 → ℝ) 0))
      (weight g m ((D.C : E3 → ℝ) 0)) (weight g m (ctAt L e D.cov))
      (restrictSmooth σ hσ X ζ) φ ∂M.P := by
  funext φ
  obtain ⟨h₁,h₂⟩ := poly_mean x hz j M φ
  let V := weight (hσ := hσ) (X := X) g m (ctAt L e D.cov)
  have hi' := hi φ
  rw [rest,meanMark,mark,← h₂]
  simp only [hw] at hi' ⊢
  erw [← integral_mul_const,← integral_sub hi' (h₁.mul_const (V φ))]
  simp only [mark,correction,diff,V,weight,mul_sub]

def price (K r v t : ℝ) (j : Power) : ℝ≥0∞ :=
  ENNReal.ofReal (noiseCost K r j.degree) * j.cost v t

include hz hw H H' hk ha hg hc hl hx h8 hgm hp in
theorem fine_star :
    let v := (D.C : E3 → ℝ) 0
    let t := referenceRadius L e
    Regular (rest M w x z j g m) ∧
      zeroFieldNorm t (rest M w x z j g m) ≤ price K₀ κ' v t j *
        ENNReal.ofReal (CL*gbar) * 2^X.card := by
  intro v t
  let h := activityRadius c gbar
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hg _)
  have ht : 0 < t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl) _
  have hα : 0 ≤ fluctuationStrength L e κ' := by unfold fluctuationStrength; positivity
  let htX := H.traceBound hk hx.2 hα
  have hw' := mark_norm x hz j htX H hk hg hc hl hx h8 hgm
  have hf : fieldNorm h κ w ≠ ⊤ := by
    rw [hw]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) (j.cost_fin _ _)) hw'.1
  have hs : zeroFieldNorm t w ≠ ⊤ := by
    rw [hw]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (j.cost_fin _ _) (by finiteness)) hw'.2
  have hi := (H.taylorFluctuation 0 _ hx w
    (ENNReal.add_ne_top.mpr ⟨hs,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩)).1
  refine ⟨(H.mean_jet hk hα hh hx.2 w hf).1.sub (mark_regular x hz j htX _ _ _),?_⟩
  rw [rest_eq x hz j hw hi]
  have hU := (H.stability _ _ hx.2 (blockRegion X) (region_meas _) (Set.Subset.refl _) _ _ hgm).1
  rw [potential_full] at hU
  have hV := stable_tilde H hx hgm
  have hu (u : ℝ) : Regular (weight (X := X) (hσ := hσ) g m u) :=
    (htX.potential_regular MeasurableSet.univ _ _ _).neg.exp
  have hR := H.regulator X 0 hx.2 0
  have hR' := H'.regulator X 0 hx.2 0
  exact correction_star htX ht (regular x hz j htX v) (hu v) (hu (ctAt L e D.cov))
    (budget x hz j htX v ht) hk ENNReal.ofReal_ne_top (j.cost_fin _ _) (by finiteness)
    (star_stable hU) (star_stable hV) hR.2.1 hR'.2.1 hR'.2.2.2.2.1
    (noise_size H hk ha hl hx _ j.degree_le) ENNReal.ofReal_ne_top hp

theorem p_cost (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c (1/8) G σ L hσ e gbar p D M)
    (hgm : InCouplingRange A gbar (1/6) g m) (l : Blk) :
    fluctNorm (referenceRadius L e) κ (fluctuationStrength L e κ')
      (diff (X := {l}) (hσ := hσ) (weight g m ((D.C : E3 → ℝ) 0))
        (weight g m (ctAt L e D.cov))) ≤ ENNReal.ofReal (CL*gbar) := by
  unfold ctAt scalingDimension
  rw [show -(2*((3-e)/4)) = -(3-e)/2 by ring]
  exact (H.pBound l g m (1/6) (by norm_num) le_rfl hgm).2

end
end ConformalPhi4.BMS.Wick
