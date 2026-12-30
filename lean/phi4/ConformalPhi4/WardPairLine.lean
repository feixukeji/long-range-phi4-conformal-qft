import ConformalPhi4.WardNoiseMark
import ConformalPhi4.WardNoiseLinear

/-! Keep the vacuum and the extraction coefficients fixed while moving
a second mark into the ordinary input. -/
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

def raw (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K w : ∀ X, Activity σ hσ X) (r : Sm → ℝ) :=
  let U := along ho e D μ u K w (fun _ => 1) 0
  post L e D μ u (U + slope ho e D μ u K w r) - post L e D μ u U

theorem raw_eq (r : Sm → ℝ) :
    raw ho e D.cov M.P u K w r = response T r := by
  unfold raw
  rw [ordinary T]
  simp only [response,send,push,zero_mul,one_mul,add_zero]
  rfl

theorem response_one : response T (fun _ => 1) = T.marked := by
  rw [← raw_eq T]
  unfold raw slope
  dsimp only
  rw [add_sub_cancel,ordinary T,ordinary T]
  rfl

lemma perturb_swap (K v w : ∀ X, Activity σ hσ X) (a z : ℂ) :
    perturb (perturb K v z) w a = perturb (perturb K w a) v z := by
  apply activities_ext
  funext X φ
  change K X φ + z*v X φ + a*w X φ = K X φ + a*w X φ + z*v X φ
  ring

include hF hW in
lemma perturb_global (z : ℂ) :
    globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => perturb K w z X) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hF,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW⟩) (perturb_le K w L 0 0 _ _ 0 z).1

include hT hU in
lemma perturb_global_star (z : ℂ) :
    globalZeroNorm L 0 0 (referenceRadius L e) (fun X => perturb K w z X) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hT,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU⟩) (perturb_le K w L 0 0 0 0 _ z).2

include H hk ha hh hc H' hr hg hK hw hF hW hv hx hV in
theorem second_affine (ho : Odd L) (a z : ℂ) (X) (φ : Field σ hσ X) :
    let f := fun z => along ho e D.cov M.P u (perturb K v z) w r a X φ
    Ins.Comb (up (L := L) x ∈ X) (1-z) z (f z) (f 0) (f 1) := by
  intro f
  simp only [f,along,perturb_swap K v w]
  exact along_affine H hk ha hh hc H' hr hg (perturb_supported hK hw a) hv hx
    (perturb_global hF hW a) hV ho z X φ

lemma affine_sum {p : Prop} {a b m n q u v w : ℂ}
    (h : Ins.Comb p a b m n q) (h' : Ins.Comb p a b u v w) :
    Ins.Comb p a b (m+u) (n+v) (q+w) ∧ Ins.Comb p a b (m-u) (n-v) (q-w) := by
  constructor
  · exact ⟨fun hp => by rw [h.1 hp,h'.1 hp]; ring,fun hp =>
      ⟨congrArg₂ _ (h.2 hp).1 (h'.2 hp).1,congrArg₂ _ (h.2 hp).2 (h'.2 hp).2⟩⟩
  · exact ⟨fun hp => by rw [h.1 hp,h'.1 hp]; ring,fun hp =>
      ⟨congrArg₂ _ (h.2 hp).1 (h'.2 hp).1,congrArg₂ _ (h.2 hp).2 (h'.2 hp).2⟩⟩

include H hk ha hh hc H' hr hg hK hw hF hW hv hx hV in
theorem raw_affine (ho : Odd L) (z : ℂ) (X) (φ : Field σ hσ X) :
    let f := fun z => raw ho e D.cov M.P u (perturb K v z) w r X φ
    Ins.Comb (up (L := L) x ∈ X) (1-z) z (f z) (f 0) (f 1) := by
  intro f
  have h₁ := second_affine H hk ha hh hc H' (no_noise M) hg hK hw hF hW hv hx hV ho 0 z
  have h₂ (a) := second_affine H hk ha hh hc H' hr hg hK hw hF hW hv hx hV ho a z
  simp only [f,raw,slope,Pi.sub_apply]
  refine (affine_sum (post_affine ho.pos (by ring) ?_ X φ) (post_affine ho.pos (by ring) h₁ X φ)).2
  intro Y ψ
  exact (affine_sum (h₁ Y ψ) (affine_sum (h₂ 1 Y ψ) (h₂ 0 Y ψ)).2).1

def crossing (ho : Odd L) (e : ℝ) (D : Cov) (μ : Measure Sm) (u : StepInput σ hσ)
    (K w v : ∀ X, Activity σ hσ X) (r : Sm → ℝ) :=
  raw ho e D μ u (perturb K v 1) w r - raw ho e D μ u (perturb K v 0) w r

include H hk ha hh hc H' hr hg hK hw hF hW hv hx hV in
lemma raw_line (ho : Odd L) (z : ℂ) (X) (φ : Field σ hσ X) :
    let f := fun z => raw ho e D.cov M.P u (perturb K v z) w r X φ
    f z - f 0 = z*(f 1 - f 0) := by
  intro f
  have h := raw_affine H hk ha hh hc H' hr hg hK hw hF hW hv hx hV ho z X φ
  dsimp only at h
  by_cases hp : up (L := L) x ∈ X
  · dsimp only [f]; rw [h.1 hp]; ring
  · have h' := raw_affine H hk ha hh hc H' hr hg hK hw hF hW hv hx hV ho 1 X φ
    dsimp only at h'
    dsimp only [f]; rw [(h.2 hp).1,(h'.2 hp).1,sub_self,mul_zero]

end
end ConformalPhi4.BMS.Joint
