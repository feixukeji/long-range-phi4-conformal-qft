import ConformalPhi4.WardSource
import ConformalPhi4.BMSEstimates

/-! §9.4。以 B1 在 (κ,α) 的界控制源项乘 (κ/2,α/2) 下的联合调节子。 -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4

namespace Flow.Source

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X G : Ω → ℝ}

/-- 从二次矩得到带非负权的 L¹ 界。 -/
lemma weighted {A B : ℝ} (hm : MemLp X 2 μ) (ha : (∫ ω, (X ω)^2 ∂μ) ≤ A)
    (hg : ∀ ω, 0 ≤ G ω) (hi : Integrable (fun ω => (G ω)^2) μ)
    (hb : (∫ ω, (G ω)^2 ∂μ) ≤ B) :
    Integrable (fun ω => |X ω| * G ω) μ ∧
      (∫ ω, |X ω| * G ω ∂μ) ≤ Real.sqrt A * Real.sqrt B := by
  have hgm : AEStronglyMeasurable G μ := by
    have he : G = fun ω => Real.sqrt ((G ω)^2) :=
      funext fun ω => (Real.sqrt_sq (hg ω)).symm
    exact he.symm ▸ (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  have hgl := (memLp_two_iff_integrable_sq hgm).mpr hi
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := X) (g := G)
    Real.HolderConjugate.two_two (by simpa using hm) (by simpa using hgl)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,abs_of_nonneg (hg _)] at h
  exact ⟨hm.abs.integrable_mul hgl,h.trans (mul_le_mul (Real.sqrt_le_sqrt ha)
    (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

theorem weighted_errors [IsProbabilityMeasure μ] (hX : HasGaussianLaw X μ)
    (hx : ∫ ω, X ω ∂μ = 0) {B M : ℝ} (hv : Var[X;μ] ≤ B)
    (hg : ∀ ω, 0 ≤ G ω) (hi : Integrable (fun ω => (G ω)^2) μ)
    (hb : (∫ ω, (G ω)^2 ∂μ) ≤ M) :
    Integrable (fun ω => |err μ X 1 ω| * G ω) μ ∧
    (∫ ω, |err μ X 1 ω| * G ω ∂μ) ≤ Real.sqrt (Real.exp B * Var[X;μ]) * Real.sqrt M ∧
    Integrable (fun ω => |evenErr μ X ω| * G ω) μ ∧
    (∫ ω, |evenErr μ X ω| * G ω ∂μ) ≤ Real.exp B * Var[X;μ] * Real.sqrt M := by
  obtain ⟨h,h'⟩ := square_bounds hX hx hv
  have he : MemLp (evenErr μ X) 2 μ := by
    have hh := ((err_memLp hX hx 1).add (err_memLp hX hx (-1))).const_mul (2:ℝ)⁻¹
    unfold evenErr
    simpa only [evenErr,div_eq_inv_mul,Pi.add_apply] using hh
  obtain ⟨hi₁,h₁⟩ := weighted (err_memLp hX hx 1) h hg hi hb
  obtain ⟨hi₂,h₂⟩ := weighted he h' hg hi hb
  rw [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (variance_nonneg _ _))] at h₂
  exact ⟨hi₁,h₁,hi₂,h₂⟩

end Flow.Source

namespace BMS
open Flow Flow.FC Tiling Source
noncomputable section

variable {σ L : ℕ} {hσ : 2 ≤ σ} {Z : Finset Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

lemma jointReg_half_sq (κ α : ℝ) (ζ φ : Field σ hσ Z) :
    (jointReg (κ/2) (α/2) ζ φ)^2 = jointReg κ α ζ φ := by
  unfold jointReg fluctReg largeReg
  simp only [← Real.exp_add,pow_two]
  congr 1; ring

/-- 以半强度调节子计量时，外源插入与同奇偶部分的两种积分界。 -/
theorem LocalEstimates.source_weight
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    {i : ℕ} (hz : ∀ z ∈ Z, z.lev = i) (φ : Field σ hσ Z)
    {X : Sm → ℝ} (hX : HasGaussianLaw X M.P) (hx : ∫ ζ, X ζ ∂M.P = 0)
    {B : ℝ} (hv : Var[X;M.P] ≤ B) :
    let R := fun ζ => jointReg (κ/2) (fluctuationStrength L e κ'/2) (restrictSmooth σ hσ Z ζ) φ
    let b := Real.sqrt (2 ^ Z.card * largeReg (3*κ) φ)
    Integrable (fun ζ => |err M.P X 1 ζ| * R ζ) M.P ∧
    (∫ ζ, |err M.P X 1 ζ| * R ζ ∂M.P) ≤ Real.sqrt (Real.exp B * Var[X;M.P]) * b ∧
    Integrable (fun ζ => |evenErr M.P X ζ| * R ζ) M.P ∧
    (∫ ζ, |evenErr M.P X ζ| * R ζ ∂M.P) ≤ Real.exp B * Var[X;M.P] * b := by
  have := M.probability
  obtain ⟨_,_,hi,_,_,hb⟩ := H.regulator Z i hz φ
  intro R b
  refine weighted_errors hX hx hv (G := R) ?_ ?_ ?_
  · intro ζ; unfold R jointReg fluctReg largeReg; positivity
  · simp only [R,jointReg_half_sq]; exact hi
  · simp only [R,jointReg_half_sq]; exact hb

end
end BMS
end ConformalPhi4
