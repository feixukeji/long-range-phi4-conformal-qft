import ConformalPhi4.WardMirrorMaps
import ConformalPhi4.WardEvenPolynomial

/-! Reflected coefficients for the one-point Taylor projection. Only
smooth directions enter the coefficients. The inputs are arbitrary
activities on the full Sobolev spaces. -/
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

theorem Symmetric.mean (M : FluctuationLaw D) {w : ∀ X, Activity σ hσ X}
    (h : Symmetric i (fun X => w X)) :
    Symmetric i (fun X => meanMark M.P (w X)) := by
  intro X φ ψ hr
  dsimp only
  rw [meanMark,meanMark,integral_noise M i]
  exact integral_congr_ae (ae_of_all _ fun ζ => h X _ _ ((Rel.smooth i X _ ζ).add hr))

lemma rel_zero (i : Fin 3) (X : Finset Blk) :
    Rel i (0 : Field σ hσ X) (0 : Field σ hσ (mirror i X)) := by
  have h := Rel.smooth (hσ := hσ) i X (mirror i X) 0
  rw [show reflectSmooth i 0 = 0 by ext; rfl,map_zero,map_zero] at h
  exact h

theorem Symmetric.sub_zero (hf : Symmetric i F) (hv : Symmetric i V) :
    Symmetric i (fun X => residual (F X) (V X)) := by
  intro X φ ψ hr
  dsimp only
  rw [Projection.residual,Projection.residual,matchZero,matchZero,hf X φ ψ hr,hv X φ ψ hr,
    hf X 0 0 (rel_zero i X),hv X 0 0 (rel_zero i X)]

theorem Symmetric.diagonal (hf : Symmetric i F) (hr : Regular (F X))
    (hs : Regular (F Yᵢ)) {a b : Sm} (he : reflectSmooth i a = b)
    {n : ℕ} (hn : n ≤ 9) :
    diag n (F Yᵢ) (restrictSmooth σ hσ Yᵢ b) =
    diag n (F X) (restrictSmooth σ hσ X a) := by
  rw [diag_line (smooth_regular hs) hn,diag_line (smooth_regular hr) hn]
  congr 1
  funext t
  rw [← map_smul,← map_smul,← he]
  have h := Rel.smooth (hσ := hσ) i X Yᵢ (t • a)
  rw [show reflectSmooth i (t • a) = t • reflectSmooth i a by ext; rfl] at h
  exact hf X _ _ h

lemma flip_axis (i : Fin 3) : reflectSmooth i (crdF i 0) = -(crdF i 0) := by
  ext z
  change reflectE i z i - 0 = -(z i - 0)
  simp [reflectE_apply]

theorem Symmetric.slope (hf : Symmetric i F) (hr : Regular (F X)) (hs : Regular (F Yᵢ)) :
    fderiv ℝ (F Yᵢ) 0 (ax Yᵢ 0 i) = -fderiv ℝ (F X) 0 (ax X 0 i) := by
  have h := hf.diagonal hr hs (flip_axis i) (by decide : 1 ≤ 9)
  rw [map_neg,Projection.diag,Projection.diag,iteratedFDeriv_one_apply,iteratedFDeriv_one_apply,map_neg] at h
  have hh := congrArg Neg.neg h
  rw [neg_neg] at hh
  exact hh

theorem Symmetric.cross (hf : Symmetric i F) (hr : Regular (F X)) (hs : Regular (F Yᵢ)) :
    hess (F Yᵢ) (o Yᵢ) (ax Yᵢ 0 i) = -hess (F X) (o X) (ax X 0 i) := by
  have h₀ : reflectSmooth i (cst 1) = cst 1 := by ext; rfl
  have h₁ : reflectSmooth i (cst 1 + crdF i 0) = cst 1 + -(crdF i 0) := by
    calc
      _ = cst 1 + reflectSmooth i (crdF i 0) := by ext; rfl
      _ = _ := by rw [flip_axis]
  have h₂ := hf.diagonal hr hs h₀ (by decide : 2 ≤ 9)
  have h₃ := hf.diagonal hr hs (flip_axis i) (by decide : 2 ≤ 9)
  have h₄ := hf.diagonal hr hs h₁ (by decide : 2 ≤ 9)
  simp only [map_add,map_neg] at h₃ h₄
  have h₅ := polarization (smooth_regular hs) (o Yᵢ) (-(ax Yᵢ 0 i))
  rw [map_neg] at h₅
  have h₆ := polarization (smooth_regular hr) (o X) (ax X 0 i)
  change diag 2 (F Yᵢ) (o Yᵢ) = diag 2 (F X) (o X) at h₂
  change diag 2 (F Yᵢ) (-(ax Yᵢ 0 i)) = diag 2 (F X) (ax X 0 i) at h₃
  change diag 2 (F Yᵢ) (o Yᵢ + -(ax Yᵢ 0 i)) = diag 2 (F X) (o X + ax X 0 i) at h₄
  rw [h₂,h₃,h₄] at h₅
  linear_combination (h₅-h₆)/2

end
end ConformalPhi4.BMS.Mirror
