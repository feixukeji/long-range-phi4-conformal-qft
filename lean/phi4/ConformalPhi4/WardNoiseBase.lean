import ConformalPhi4.WardNoiseExtract

/-! When both increments contain the anchor there is no mixed term
at extraction. Thus all estimates use the original gas as background. -/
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

variable {V W : RemainderData σ hσ}

include ho in
lemma send_change {J : ∀ X, Activity σ hσ X} (hy : At y V)
    (hj : ∀ X, y ∉ X → ∀ φ, J X φ = K X φ) :
    send L e D.cov M.P u J V = send L e D.cov M.P u K V := by
  let U : RemainderData σ hσ := fun X φ => J X φ - K X φ
  have hu : At y U := fun X hx φ => sub_eq_zero.mpr (hj X hx φ)
  have h₁ : push L e D.cov M.P u K (U+V) 1 = push L e D.cov M.P u J V 1 := by
    unfold push
    congr 1
    funext X φ
    simp only [U,Pi.add_apply,one_mul]
    ring
  have h₂ : push L e D.cov M.P u K U 1 = push L e D.cov M.P u J V 0 := by
    unfold push
    congr 1
    funext X φ
    simp only [U,one_mul,zero_mul]
    ring
  funext Z φ
  have h := send_linear (ho := ho) (K := K) (M := M) (u := u) hu hy
    (V := U+V) (a := 1) (b := 1) (fun _ _ => by simp) Z φ
  simp only [send,Pi.sub_apply,h₁,h₂,push_zero,one_mul] at h ⊢
  linear_combination h

def response (T : StepLine M ho u K w y) (r : Sm → ℝ) :=
  send L e D.cov M.P u (T.J 0) (slope ho e D.cov M.P u K w r)

theorem response_at {r : Sm → ℝ} (hy : At (up (L := L) y) (slope ho e D.cov M.P u K w r)) :
    response T r = push L e D.cov M.P u (T.J 1) (slope ho e D.cov M.P u K w r) 1 - T.output 1 := by
  rw [response,← send_change (ho := ho) (J := T.J 1) hy (fun X hx φ => ((T.affine 1 X φ).2 hx).1),
    send,push_zero]
  rfl

end
end ConformalPhi4.BMS.Joint
