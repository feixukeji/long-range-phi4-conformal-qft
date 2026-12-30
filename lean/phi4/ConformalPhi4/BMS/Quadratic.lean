import ConformalPhi4.BMS.QuadraticFluct

/-! 附录 A：零余项路径的二次消去。

`Expansion` 和 `FinitePoly` 逐项处理涨落积分；`Quad.fluct_lead` 只保留
单个 Q、单个 P 和两个不同的 P。`Quad.coefficient` 在半开块分割上
合并核和局部项。局部项与抽取相消，真空归一在此阶只取常数项。
-/
open MeasureTheory Finset
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical Extraction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option Elab.async false

namespace Quad
variable {σ L : ℕ} {hσ : 2 ≤ σ} {K₁ ε : ℝ} {D : CovarianceData K₁ σ L ε}
  {M : FluctuationLaw D} {Z : Finset Blk}

def mark (M : FluctuationLaw D) (u : StepInput σ hσ) (φ : Field σ hσ Z)
    (z : ℂ) (W : Finset Blk) (l : Blk) :=
  if h : l ∈ Z then counter L ε D.cov M.P (bareR u) z W
    (restrictField (singleton_subset_iff.mpr h) φ) else 0

def normTerm (M : FluctuationLaw D) (u : StepInput σ hσ) (z : ℂ) (l : Blk) :=
  ∑ W ∈ sm L l, vacuum L ε D.cov M.P (bareR u) z W l

lemma counter_lead (M : FluctuationLaw D) (u : StepInput σ hσ) (φ : Field σ hσ Z)
    (W : Finset Blk) (l : Blk) :
    Lead (fun z => mark M u φ z W l) (subtraction D (coupling L ε u.g) φ W l) := by
  by_cases h : l ∈ Z
  · simp only [mark,subtraction,dif_pos h,counter]
    exact Lead.cubic ..
  · simp only [mark,subtraction,dif_neg h]
    exact Lead.zero

lemma vacuum_data (M : FluctuationLaw D) (u : StepInput σ hσ) (l : Blk) :
    DifferentiableAt ℂ (fun z => normTerm M u z l) 0 ∧ normTerm M u 0 l = 0 := by
  simp only [normTerm,vacuum]
  constructor
  · fun_prop
  · simp

lemma display (M : FluctuationLaw D) (ho : Odd L) (u : StepInput σ hσ) (hz : IsPoly L 1 Z)
    (φ : Field σ hσ Z) (z : ℂ) :
    path L ho ε D.cov M.P (bareR u) z Z φ =
      extractStep L (nb Z) (blockedWeight L (kids L (nb Z)) (fineWeight ho ε D.cov u.g u.m φ))
        (sumStep M ho u φ z) (mark M u φ z) (normTerm M u z) Z := by
  simp only [path,if_pos hz,finiteStep,image_kids ho (i := 0) (nb_lev hz.2),extractStep]
  rfl

theorem quadratic_lead (H : Params M) (u : StepInput σ hσ) (hg : 0 < u.g.re)
    {v : WeightedKernels} (hv : CovarianceKernels L ε D.cov v) (hz : IsPoly L 1 Z)
    (φ : Field σ hσ Z) :
    Lead (fun z => path L H.ho ε D.cov M.P (bareR u) z Z φ)
      (second L H.ho ε D.cov v u Z φ) := by
  let w := fineWeight H.ho ε D.cov u.g u.m φ
  let A := Extraction.wt w (kids L Z)
  let g := coupling L ε u.g
  let Q := localQ L 1 g D.cov.Cp (v + transport H.ho ε u.w) φ
  let B := if Z ∈ SmA L (nb Z) then ∑ i ∈ Z, subtraction D g φ Z i else 0
  have hk (Y : Finset Blk) : ∃ b, Lead (fun z => sumStep M H.ho u φ z Y) b ∧
      (Y = Z → b = A * (Q+B)) := by
    by_cases h : Y = Z
    · subst Y
      have h' := fluct_lead H u hg φ hz
      rw [coefficient H u hv hz φ] at h'
      exact ⟨_,h',fun _ => rfl⟩
    · obtain ⟨b,hb⟩ := any_step H u hg φ Y
      exact ⟨b,hb,fun e => (h e).elim⟩
  choose k hK he using hk
  have h := extract_lead L (blockedWeight L (kids L (nb Z)) w)
    (K := sumStep M H.ho u φ) (k := k) hK (F := mark M u φ)
    (f := subtraction D g φ) (counter_lead M u φ) (E := normTerm M u)
    (vacuum_data M u) (mem_polys.mpr ⟨self_nb Z,hz.1.1⟩)
  rw [he Z rfl,blocked H.ho hz] at h
  have hid : A*(Q+B) - A*B = second L H.ho ε D.cov v u Z φ := by
    rw [show A*(Q+B)-A*B = Q*A by ring,show A = _ from weight_total H u φ hz]
    rfl
  change Lead _ (A*(Q+B)-A*B) at h
  rw [hid] at h
  simp_rw [display M H.ho u hz φ]
  exact h
end Quad

/-- Appendix A, quadratic coefficient of the interpolated step with zero remainder. -/
theorem quadratic_vanish {σ L : ℕ} {hσ : 2 ≤ σ} {K₁ ε : ℝ}
    {D : CovarianceData K₁ σ L ε} (M : FluctuationLaw D) (hs : 4 ≤ σ) (ho : Odd L)
    (hl : 180 ≤ L) (h₁ : 0 < K₁) (he : ε ∈ Set.Ioc (0:ℝ) (1/5))
    (u : StepInput σ hσ) (hg : 0 < u.g.re) (v : WeightedKernels)
    (hv : CovarianceKernels L ε D.cov v) (Z : Finset Blk) (hz : IsPoly L 1 Z)
    (φ : Field σ hσ Z) :
    Vanish 2 (fun z => path L ho ε D.cov M.P (bareR u) z Z φ -
      z^2 * second L ho ε D.cov v u Z φ) := by
  exact (Quad.quadratic_lead (M := M) ⟨hs,ho,le_trans (by decide : 1 ≤ 180) hl,h₁,he⟩
    u hg hv hz φ).vanish

end
end ConformalPhi4.BMS.Order.Interpolation
