import ConformalPhi4.WardPairLine

/-! Polarization in the second mark, including the product of the
ordinary fluctuation with the marked response at extraction. -/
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
variable {v : ∀ X, Activity σ hσ X} {x : Blk}
  (hv : SupportedOnPolymers L 0 (fun X => v X))
  (hx : ∀ X, x ∉ X → ∀ φ, v X φ = 0)
  (hV : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => v X) ≠ ⊤)
  (hZ : globalZeroNorm L 0 0 (referenceRadius L e) (fun X => v X) ≠ ⊤)
variable {v₁ v₂ : ∀ X, Activity σ hσ X}
  (hv₁ : SupportedOnPolymers L 0 (fun X => v₁ X))
  (hv₂ : SupportedOnPolymers L 0 (fun X => v₂ X))
  (hx₁ : ∀ X, x ∉ X → ∀ φ, v₁ X φ = 0)
  (hx₂ : ∀ X, x ∉ X → ∀ φ, v₂ X φ = 0)
  (hf₁ : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => v₁ X) ≠ ⊤)
  (hf₂ : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => v₂ X) ≠ ⊤)
  {a b' : ℂ} (heq : ∀ X φ, v X φ = a*v₁ X φ + b'*v₂ X φ)

include H hk ha hh hc H' hr hg hK hw hF hW hv₁ hv₂ hx₁ hx₂ hf₁ hf₂ heq in
lemma second_middle (ho : Odd L) (c z : ℂ) (X) (φ : Field σ hσ X) :
    let f := fun v z => along ho e D.cov M.P u (perturb K v z) w r c X φ
    Ins.Comb (up (L := L) x ∈ X) (1/2) (1/2)
      (f v z) (f v₁ (2*a*z)) (f v₂ (2*b'*z)) := by
  intro f
  by_cases hz : IsPoly L 1 X
  swap
  · have h (v z) : f v z = 0 := fluct_supported _ _ _ X hz φ
    simp only [h]
    exact Ins.Comb.zero
  let U := perturb K w c
  have hs := perturb_supported hK hw c
  have hf := perturb_global hF hW c
  have hline : LineAt x (1/2) (1/2) (perturb U v z)
      (perturb U v₁ (2*a*z)) (perturb U v₂ (2*b'*z)) := by
    intro Y ψ
    change Ins.Comb _ _ _ (U Y ψ + z*v Y ψ) (U Y ψ + (2*a*z)*v₁ Y ψ)
      (U Y ψ + (2*b'*z)*v₂ Y ψ)
    rw [heq]
    exact ⟨fun _ => by ring,fun h => by simp [hx₁ _ h,hx₂ _ h]⟩
  simp only [f,along,perturb_swap K v w,perturb_swap K v₁ w,perturb_swap K v₂ w,as_fine hz]
  exact H.affine_fine ho hz hk ha hg hc hh hline (by norm_num)
    (perturb_finite hs hv₁ hf hf₁ ho.pos _) (perturb_finite hs hv₂ hf hf₂ ho.pos _)
    hr.meas (hr.local H' hk ha (kids_level ho (i := 0) hz.2)) _ _

include H hk ha hh hc H' hr hg hK hw hF hW hv₁ hv₂ hx₁ hx₂ hf₁ hf₂ heq in
lemma raw_middle (ho : Odd L) (z : ℂ) (X) (φ : Field σ hσ X) :
    let f := fun v z => raw ho e D.cov M.P u (perturb K v z) w r X φ
    f v z = 1/2 * f v₁ (2*a*z) + 1/2 * f v₂ (2*b'*z) := by
  intro f
  have h₁ := second_middle H hk ha hh hc H' (no_noise M) hg hK hw hF hW hv₁ hv₂ hx₁ hx₂
    hf₁ hf₂ heq ho 0 z
  have h₂ c := second_middle H hk ha hh hc H' hr hg hK hw hF hW hv₁ hv₂ hx₁ hx₂ hf₁ hf₂ heq ho c z
  have h : Ins.Comb (up (L := L) x ∈ X) (1/2) (1/2)
      (f v z) (f v₁ (2*a*z)) (f v₂ (2*b'*z)) := by
    simp only [f,raw,slope,Pi.sub_apply]
    refine (affine_sum (post_affine ho.pos (by norm_num) ?_ X φ)
      (post_affine ho.pos (by norm_num) h₁ X φ)).2
    intro Y ψ
    exact (affine_sum (h₁ Y ψ) (affine_sum (h₂ 1 Y ψ) (h₂ 0 Y ψ)).2).1
  by_cases hz : up (L := L) x ∈ X
  · exact h.1 hz
  rw [← (h.2 hz).1,← (h.2 hz).2]; ring

include H hk ha hh hc H' hr hg hK hw hF hW hv₁ hv₂ hx₁ hx₂ hf₁ hf₂ heq in
theorem crossing_right (ho : Odd L) (X) (φ : Field σ hσ X) :
    let f v := crossing ho e D.cov M.P u K w v r X φ
    f v = a*f v₁ + b'*f v₂ := by
  intro f
  have h z := raw_middle H hk ha hh hc H' hr hg hK hw hF hW hv₁ hv₂ hx₁ hx₂ hf₁ hf₂ heq ho z X φ
  have h₁ := raw_line H hk ha hh hc H' hr hg hK hw hF hW hv₁ hx₁ hf₁ ho (2*a) X φ
  have h₂ := raw_line H hk ha hh hc H' hr hg hK hw hF hW hv₂ hx₂ hf₂ ho (2*b') X φ
  simp only [f,crossing,Pi.sub_apply]
  have h' := h 1
  have h₀ := h 0
  simp only [mul_one,mul_zero] at h' h₀
  linear_combination h' - h₀ + h₁/2 + h₂/2

include H hk ha hh hc H' hr hg hd hK hw hF hW hv₁ hv₂ hx₁ hx₂ hf₁ hf₂ hv hx hV heq in
theorem crossing_left (ho : Odd L) (X) (φ : Field σ hσ X) :
    let f v := crossing ho e D.cov M.P u K v w r X φ
    f v = a*f v₁ + b'*f v₂ := by
  intro f
  have h (z : ℂ) :
      raw ho e D.cov M.P u (perturb K w z) v r X φ =
        a*raw ho e D.cov M.P u (perturb K w z) v₁ r X φ +
        b'*raw ho e D.cov M.P u (perturb K w z) v₂ r X φ := by
    have hs := perturb_supported hK hw z
    have hf := perturb_global hF hW z
    obtain ⟨T⟩ := H.stepLine (u := u) hk ha ho hd hg hh hc hs hv hf hV hx
    obtain ⟨T₁⟩ := H.stepLine (u := u) hk ha ho hd hg hh hc hs hv₁ hf hf₁ hx₁
    obtain ⟨T₂⟩ := H.stepLine (u := u) hk ha ho hd hg hh hc hs hv₂ hf hf₂ hx₂
    rw [raw_eq T,raw_eq T₁,raw_eq T₂]
    exact response_mark H hk ha hh T hc H' hr hg hs hf T₁ T₂ hv₁ hv₂ hx₁ hx₂ hf₁ hf₂ heq X φ
  simp only [f,crossing,Pi.sub_apply,h]
  ring

end
end ConformalPhi4.BMS.Joint
