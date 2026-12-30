import ConformalPhi4.WardNoiseSlope

/-! Extraction on raw data and its exact dependence on the increment. -/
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

open Ins
variable {V V₁ V₂ : RemainderData σ hσ}

/-- The extraction formula before choosing activity representatives. -/
def post (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (F : RemainderData σ hσ) : RemainderData σ hσ := fun Z φ =>
  if IsPoly L 1 Z then extractStep L (nb Z)
    (fun l => if hl : l ∈ Z then Complex.exp (-coarsePotential L e D u.g u.m
      (restrictField (singleton_subset_iff.mpr hl) φ)) else 1)
    (fun X => if hX : X ⊆ Z then F X (restrictField hX φ) else 0)
    (fun W l => if hl : l ∈ Z then stepF₀ L e D μ u W l +
      stepF₁ L e D μ u W l (restrictField (singleton_subset_iff.mpr hl) φ) else 0)
    (fun l => ∑ W ∈ sm L l, stepF₀ L e D μ u W l) Z else 0

def push (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K : ∀ X, Activity σ hσ X) (V : RemainderData σ hσ) (z : ℂ) :=
  post L e D μ u (fun X φ => K X φ + z * V X φ)

def send (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K : ∀ X, Activity σ hσ X) (V : RemainderData σ hσ) :=
  push L e D μ u K V 1 - push L e D μ u K V 0

lemma push_zero : push L e D.cov M.P u K V 0 = extractBackground L e D.cov M.P u K := by
  simp only [push,zero_mul,add_zero]; rfl

lemma push_rep (J : ∀ X, Activity σ hσ X) (he : ∀ X, (J X).toFun = V X) (z : ℂ) :
    push L e D.cov M.P u K V z = extractBackground L e D.cov M.P u (perturb K J z) := by
  have hu (X) (φ) : K X φ + z * V X φ = perturb K J z X φ := by rw [← he]; rfl
  simp only [push,hu]; rfl

lemma send_support : SupportedOnPolymers L 1 (send L e D.cov M.P u K V) := by
  intro Z hZ φ
  simp [send,push,post,hZ]

lemma post_affine (hl : 0 < L) {a b : ℂ} (hab : a+b = 1)
    (hv : ∀ X φ, Comb (y ∈ X) a b (V X φ) (V₁ X φ) (V₂ X φ)) (Z) (φ : Field σ hσ Z) :
    Comb (y ∈ Z) a b (post L e D.cov M.P u V Z φ) (post L e D.cov M.P u V₁ Z φ)
      (post L e D.cov M.P u V₂ Z φ) := by
  unfold post
  split_ifs
  · unfold extractStep
    refine Comb.mul_left (Comb.extr_affine (tch_refl hl) hab ?_ _ _ _ _ _ _) _
    intro X
    split_ifs
    · exact hv X _
    · exact Comb.zero
  · exact Comb.zero

def At (y : Blk) (F : RemainderData σ hσ) := ∀ X, y ∉ X → ∀ φ, F X φ = 0

include ho in
lemma push_affine (hv : At y V) (z : ℂ) (Z) (φ : Field σ hσ Z) :
    let F := push L e D.cov M.P u K V
    Comb (y ∈ Z) (1-z) z (F z Z φ) (F 0 Z φ) (F 1 Z φ) := by
  intro F
  unfold F push
  refine post_affine ho.pos (by ring) (fun X ψ => ?_) _ _
  exact ⟨fun _ => by ring,fun hn => by simp [hv X hn]⟩

include ho in
lemma send_off (hv : At y V) : At y (send L e D.cov M.P u K V) := by
  intro Z hn φ
  exact sub_eq_zero.mpr (((push_affine (ho := ho) (K := K) (M := M) (u := u) hv 1 Z φ).2 hn).1)

include ho in
theorem push_eq (hv : At y V) (z : ℂ) (Z) (φ : Field σ hσ Z) :
    let F := push L e D.cov M.P u K V
    F z Z φ - F 0 Z φ = z * (F 1 Z φ - F 0 Z φ) := by
  intro F
  have h := push_affine (ho := ho) (K := K) (M := M) (u := u) hv z Z φ
  by_cases hx : y ∈ Z
  · have he : F z Z φ = (1-z)*F 0 Z φ + z*F 1 Z φ := h.1 hx
    rw [he]; ring
  · have h₀ : F z Z φ = F 0 Z φ := (h.2 hx).1
    have h₁ : F 1 Z φ = F 0 Z φ := ((h.2 hx).2.symm.trans h₀)
    rw [h₀,h₁,sub_self,mul_zero]

include ho in
theorem send_linear (h₁ : At y V₁) (h₂ : At y V₂) {a b : ℂ}
    (he : ∀ X φ, V X φ = a*V₁ X φ + b*V₂ X φ) (Z) (φ : Field σ hσ Z) :
    let F := send L e D.cov M.P u K
    F V Z φ = a*F V₁ Z φ + b*F V₂ Z φ := by
  let f := push L e D.cov M.P u K
  have h (z : ℂ) : f V z Z φ = (1/2)*f V₁ (2*a*z) Z φ + (1/2)*f V₂ (2*b*z) Z φ := by
    have H : Comb (y ∈ Z) (1/2) (1/2) (f V z Z φ)
        (f V₁ (2*a*z) Z φ) (f V₂ (2*b*z) Z φ) := by
      unfold f push
      refine post_affine ho.pos (by norm_num) (fun X ψ => ?_) _ _
      rw [he]
      exact ⟨fun _ => by ring,fun hn => by simp [h₁ X hn,h₂ X hn]⟩
    by_cases hz : y ∈ Z
    · exact H.1 hz
    rw [← (H.2 hz).1,← (H.2 hz).2]; ring
  have h₃ := push_eq (ho := ho) (K := K) (M := M) (u := u) h₁ (2*a*1) Z φ
  have h₄ := push_eq (ho := ho) (K := K) (M := M) (u := u) h₂ (2*b*1) Z φ
  intro F
  change f V 1 Z φ - f V 0 Z φ =
    a * (f V₁ 1 Z φ - f V₁ 0 Z φ) + b * (f V₂ 1 Z φ - f V₂ 0 Z φ)
  rw [h 1,h 0]
  simp only [mul_zero]
  unfold f
  dsimp only at h₃ h₄
  linear_combination (h₃ + h₄)/2

end
end ConformalPhi4.BMS.Joint
