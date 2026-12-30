import ConformalPhi4.WardMirrorModes
import ConformalPhi4.WardProjectionFine

/-! Reflection removes the three slopes and the three mixed Hessian
coefficients in the central block. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {F V : RemainderData σ hσ}
local notation "Yᵢ" => mirror i X
local notation "o" => Spatial.one σ hσ
local notation "ax" => Spatial.axis σ hσ
open FSp

lemma reflect_origin (i : Fin 3) : reflectBlock i Δ₀ = Δ₀ := by
  ext j <;> simp [reflectBlock,Δ₀]

theorem antisymmetric_sum (hl : 0 < L) (i : Fin 3) (a : Finset Blk → ℂ)
    (ha : ∀ X, IsPoly L 0 X → a (mirror i X) = -a X) :
    ∑ X ∈ sm L Δ₀, a X = 0 := by
  have hsm := (sm_reflect hl i Δ₀).trans (congrArg (sm L) (reflect_origin i))
  have hs : (∑ X ∈ sm L Δ₀, a X) = ∑ X ∈ sm L Δ₀, a (mirror i X) := by
    nth_rw 1 [← hsm,sum_image]
    exact (injX i).injOn
  have he : (∑ X ∈ sm L Δ₀, a (mirror i X)) = -(∑ X ∈ sm L Δ₀, a X) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun X hx => ha X ((mem_sm_iff hl).mp hx).1
  linear_combination (hs.trans he)/2

def linearCoef (z : E3) (f v : Field σ hσ X → ℂ) (i : Fin 3) :=
  Complex.exp (v 0) * fderiv ℝ f 0 (ax X z i)

theorem slope_sum (hl : 0 < L) (hf : Symmetric i F) (hv : Symmetric i V)
    (hr : ∀ X, IsPoly L 0 X → Regular (F X)) :
    ∑ X ∈ sm L Δ₀, linearCoef 0 (F X) (V X) i = 0 := by
  refine antisymmetric_sum hl i _ (fun X hx => ?_)
  dsimp only [linearCoef]
  rw [hf.slope (hr X hx) (hr _ ((poly i).mpr hx)),hv X 0 0 (rel_zero i X),mul_neg]

theorem cross_sum (hl : 0 < L) (hf : Symmetric i F) (hv : Symmetric i V)
    (hr : ∀ X, IsPoly L 0 X → Regular (F X))
    (hs : ∀ X, IsPoly L 0 X → Regular (V X)) :
    ∑ X ∈ sm L Δ₀, crossCoef 0 (Projection.residual (F X) (V X)) (V X) i = 0 := by
  have h (X) (hx : IsPoly L 0 X) := residual_regular (hr X hx) (hs X hx)
  refine antisymmetric_sum hl i _ (fun X hx => ?_)
  dsimp only [crossCoef]
  have hm := (hf.sub_zero hv).cross (h X hx) (h _ ((poly i).mpr hx))
  rw [hm,hv X 0 0 (rel_zero i X),neg_mul]

theorem cancel {K₀ Kv CL A κ κ' c γ G gbar p : ℝ} {M : FluctuationLaw D}
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hh : 0 < activityRadius c gbar)
    (hl : 0 < L) (w : ∀ X, Activity σ hσ X)
    (hw : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
    (hs : Symmetric i (fun X => w X)) (g m : ℂ) :
    let f := fun X => meanMark M.P (w X)
    let V := fun X => tilde (X := X) (hσ := hσ) L e D.cov g m
    (∑ X ∈ sm L Δ₀, linearCoef 0 (f X) (V X) i) = 0 ∧
    (∑ X ∈ sm L Δ₀, crossCoef 0 (Projection.residual (f X) (V X)) (V X) i) = 0 := by
  intro f V
  have hV : Symmetric i V := fun _ _ _ hr => hr.match_potential rfl _ _ _
  have hr (X) (hx : IsPoly L 0 X) : Regular (f X) :=
    (H.mean_jet hk ha hh hx.2 (w X) (ne_top_of_le_ne_top hw (le_polymerNorm hl le_rfl hx _))).1
  have ht (X) (hx : IsPoly L 0 X) : Regular (V X) :=
    (H.traceBound hk hx.2 ha).potential_regular MeasurableSet.univ _ _ _
  exact ⟨slope_sum hl (hs.mean M) hV hr,cross_sum hl (hs.mean M) hV hr ht⟩

end
end ConformalPhi4.BMS.Mirror
