/-
整个模型上的权，以及条件配分函数对外层噪声的积分。
-/
import ConformalPhi4.GloA
import ConformalPhi4.EnX

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 切线不等式：`x ln(x₀/x) + x ≤ x ln(X₀/X) + x₀ X/X₀`。 -/
lemma tan_log {x x₀ X X₀ : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀) (hX : 0 < X) (hX₀ : 0 < X₀) : x * Real.log (x₀ / x) + x ≤ x * Real.log (X₀ / X) + X / X₀ * x₀ := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (x₀ / x) * (X / X₀) by positivity)
  have h2 : Real.log ((x₀ / x) * (X / X₀)) = Real.log (x₀ / x) - Real.log (X₀ / X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hx₀.ne' hx.ne', Real.log_div hX.ne' hX₀.ne', Real.log_div hX₀.ne' hX.ne']; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hx.le
  have h4 : x * ((x₀ / x) * (X / X₀) - 1) = X / X₀ * x₀ - x := by field_simp
  rw [h4] at h3
  linarith

/-- Jensen 不等式的形式：`∫ f ln(f₀/f) ≤ F ln(F₀/F)`。 -/
theorem jen_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f f₀ : Ω → ℝ} (hf : Measurable f) (hf₀ : Measurable f₀) (h1 : ∀ u, 0 < f u) (h2 : ∀ u, f u ≤ f₀ u) {F F₀ : ℝ} (hF : 0 < F)
    (hF₀ : 0 < F₀) (e1 : ∫⁻ u, ENNReal.ofReal (f u) ∂P = ENNReal.ofReal F) (e2 : ∫⁻ u, ENNReal.ofReal (f₀ u) ∂P = ENNReal.ofReal F₀) :
    ∫⁻ u, ENNReal.ofReal (f u * Real.log (f₀ u / f u)) ∂P ≤ ENNReal.ofReal (F * Real.log (F₀ / F)) := by
  have h12 : F ≤ F₀ := (ENNReal.ofReal_le_ofReal_iff hF₀.le).1 (by rw [← e1, ← e2]; exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (h2 u))
  have hl : 0 ≤ Real.log (F₀ / F) := Real.log_nonneg ((one_le_div hF).2 h12)
  have h3 : ∀ u, ENNReal.ofReal (f u * Real.log (f₀ u / f u)) + ENNReal.ofReal (f u) ≤ ENNReal.ofReal (Real.log (F₀ / F)) * ENNReal.ofReal (f u) + ENNReal.ofReal (F / F₀) * ENNReal.ofReal (f₀ u) := fun u => by
    have a1 := h1 u; have a2 : 0 < f₀ u := a1.trans_le (h2 u)
    have a3 : 0 ≤ Real.log (f₀ u / f u) := Real.log_nonneg ((one_le_div a1).2 (h2 u))
    rw [← ENNReal.ofReal_add (by positivity) a1.le, ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((tan_log a1 a2 hF hF₀).trans (le_of_eq (by ring)))
  have h4 := lintegral_mono (μ := P) h3
  rw [lintegral_add_right _ hf.ennreal_ofReal, lintegral_add_left (hf.ennreal_ofReal.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e1, e2,
    ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hF₀.ne'] at h4
  rw [mul_comm F]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h4

namespace Md

open Classical in
section

variable (m : Md) (v : VB m.s) (J : ℕ) (Ds : Finset Pos)

/-- 相互作用的权，乘常数使 `≤ 1`。 -/
noncomputable def WW₀ (u : m.Om) : ℝ≥0∞ := ENNReal.ofReal (v.κc * v.Gu (m.φ u))

/-- 整个模型上的权 `𝒲 ≤ 𝒲₀`。 -/
structure GW (𝒲 : m.Om → ℝ≥0∞) : Prop where
  meas : Measurable 𝒲
  pos : ∀ u, 0 < 𝒲 u
  le : ∀ u, 𝒲 u ≤ m.WW₀ v u
  fst : ∀ u u' : m.Om, (∀ c, (u.1 c).1 = (u'.1 c).1) → u.2 = u'.2 → 𝒲 u = 𝒲 u'

lemma WW₀_gw : m.GW v (m.WW₀ v) where
  meas := ((v.Gu_meas.comp m.φ_meas).const_mul _).ennreal_ofReal
  pos u := ENNReal.ofReal_pos.2 (mul_pos v.κ0 (v.Gu_pos _))
  le _ := le_rfl
  fst u u' h1 h2 := by simp only [WW₀, φ, h1, h2]

lemma WW₀_le (u : m.Om) : m.WW₀ v u ≤ 1 := ENNReal.ofReal_le_one.2 (v.κ1 _)

variable {m v J Ds} {𝒲 : m.Om → ℝ≥0∞} (G : m.GW v 𝒲)

include G in
lemma GW.le1 (u : m.Om) : 𝒲 u ≤ 1 := (G.le u).trans (m.WW₀_le v u)

/-- 总质量。 -/
noncomputable def ZZ (𝒲 : m.Om → ℝ≥0∞) : ℝ := (∫⁻ u, 𝒲 u ∂m.P).toReal

include G in
lemma GW.int_le : ∫⁻ u, 𝒲 u ∂m.P ≤ 1 := (lintegral_mono G.le1).trans (le_of_eq (by simp))

include G in
lemma GW.ZZ_eq : ∫⁻ u, 𝒲 u ∂m.P = ENNReal.ofReal (ZZ 𝒲) := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top G.int_le)).symm

include G in
lemma GW.ZZ_pos : 0 < ZZ 𝒲 := by
  refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top G.int_le)
  rw [Ne, lintegral_eq_zero_iff G.meas]
  intro h
  have : ∀ᵐ u ∂m.P, False := h.mono fun u hu => (G.pos u).ne' hu
  rw [ae_iff] at this; simp at this

include G in
lemma GW.ZZ_le : ZZ 𝒲 ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact G.int_le)

variable (J Ds) in
/-- 固定外层噪声的权。 -/
noncomputable def Wu (𝒲 : m.Om → ℝ≥0∞) (u : m.Om) : (((m.lo J Ds).alg (m.bJ J u)).C → Yc) → ℝ≥0∞ := fun σ => 𝒲 (m.mrg J Ds σ u)

lemma mrg_meas1 (u : m.Om) : Measurable fun σ : m.Cq J Ds → Yc => m.mrg J Ds σ u := m.mrg_meas.comp (measurable_id.prodMk measurable_const)

include G in
lemma GW.wt (u : m.Om) : Wt (Wu J Ds 𝒲 u) where
  meas := G.meas.comp (mrg_meas1 u)
  pos σ := G.pos _
  le_one σ := G.le1 _
  fst σ τ h := G.fst _ _ (fun c => by
    unfold mrg; dsimp only
    split_ifs with h1
    · exact h ⟨c.1, h1⟩
    · rfl) rfl

/-- 低一级的相互作用的权就是 `𝒲₀`。 -/
lemma W0_eq (hJ : J ≤ m.s.J) (u : m.Om) (σ : ((m.lo J Ds).alg (m.bJ J u)).C → Yc) : (v.low J Ds).W0 (m.bJ J u) σ = m.WW₀ v (m.mrg J Ds σ u) := by
  have h := m.φ_mrg (Ds := Ds) hJ σ u
  unfold WW₀
  rw [h]; rfl

include G in
lemma GW.wle (hJ : J ≤ m.s.J) (u : m.Om) (σ : ((m.lo J Ds).alg (m.bJ J u)).C → Yc) : Wu J Ds 𝒲 u σ ≤ (v.low J Ds).W0 (m.bJ J u) σ := by
  rw [W0_eq hJ]; exact G.le _

variable (J Ds) in
/-- 条件配分函数。 -/
noncomputable def zu (𝒲 : m.Om → ℝ≥0∞) (u : m.Om) : ℝ := Z0 (s := m.lo J Ds) (m.bJ J u) (Wu J Ds 𝒲 u)

include G in
lemma GW.zu_eq (u : m.Om) : ENNReal.ofReal (zu J Ds 𝒲 u) = ∫⁻ σ, 𝒲 (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) := by
  unfold zu Z0
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Zm_le (G.wt u) _ _)), Zm, Finset.compl_empty, ← lintegral_eq_lmarginal_univ]; rfl

include G in
lemma GW.zu_pos (u : m.Om) : 0 < zu J Ds 𝒲 u := Z0_pos _ (G.wt u)
include G in
lemma GW.zu_le (u : m.Om) : zu J Ds 𝒲 u ≤ 1 := Z0_le _ (G.wt u)

/-- 对低层噪声的积分是外层噪声的可测函数。 -/
lemma in_meas {F : m.Om → ℝ≥0∞} (hF : Measurable F) : Measurable fun u => ∫⁻ σ, F (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) :=
  (hF.comp (m.mrg_meas (J := J) (Ds := Ds))).lintegral_prod_left' (μ := Measure.pi fun _ : m.Cq J Ds => γY)

lemma in_mul (u : m.Om) (a : ℝ≥0∞) {F : m.Om → ℝ≥0∞} (hF : Measurable F) : a * ∫⁻ σ, F (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) = ∫⁻ σ, a * F (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) :=
  (lintegral_const_mul a (μ := Measure.pi fun _ : m.Cq J Ds => γY) (f := fun σ : m.Cq J Ds → Yc => F (m.mrg J Ds σ u)) (hF.comp (mrg_meas1 u))).symm

include G in
lemma GW.zu_meas : Measurable (zu J Ds 𝒲) := by
  have e : zu J Ds 𝒲 = fun u => (∫⁻ σ, 𝒲 (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u))).toReal := by
    funext u; rw [← G.zu_eq u, ENNReal.toReal_ofReal (G.zu_pos u).le]
  rw [e]; exact (in_meas G.meas).ennreal_toReal

include G in
/-- 外层的场的函数。 -/
lemma GW.int_b (hJ : J ≤ m.s.J) {H : Sm → ℝ≥0∞} (hH : Measurable H) : ∫⁻ u, H (m.bJ J u) * ENNReal.ofReal (zu J Ds 𝒲 u) ∂m.P = ∫⁻ u, H (m.bJ J u) * 𝒲 u ∂m.P := by
  refine Eq.trans ?_ (m.lint (Ds := Ds) hJ (F := fun u => H (m.bJ J u) * 𝒲 u) ((hH.comp (m.bJ_meas J)).mul G.meas)).symm
  refine lintegral_congr fun u => ?_
  rw [G.zu_eq u]
  refine (in_mul u _ G.meas).trans (lintegral_congr fun σ => ?_)
  exact congrArg (fun b => H b * 𝒲 (m.mrg J Ds σ u)) (m.bJ_mrg (Ds := Ds) σ u).symm

include G in
lemma GW.int_z (hJ : J ≤ m.s.J) : ∫⁻ u, ENNReal.ofReal (zu J Ds 𝒲 u) ∂m.P = ENNReal.ofReal (ZZ 𝒲) := by
  have h := G.int_b (Ds := Ds) hJ (H := fun _ => 1) measurable_const
  simp only [one_mul] at h
  rw [h, G.ZZ_eq]

lemma Fr0 (𝒲 : m.Om → ℝ≥0∞) (u : m.Om) : Fr (Wu J Ds 𝒲 u) ∅ 0 = -Real.log (zu J Ds 𝒲 u) := rfl

lemma zu0_eq (hJ : J ≤ m.s.J) (u : m.Om) : Wu J Ds (m.WW₀ v) u = (v.low J Ds).W0 (m.bJ J u) := by
  funext σ; rw [W0_eq hJ]; rfl

include G in
/-- 亏量。 -/
lemma GW.int_δ (hJ : J ≤ m.s.J) : ∫⁻ u, ENNReal.ofReal (zu J Ds 𝒲 u * (Fr (Wu J Ds 𝒲 u) ∅ 0 - Fr ((v.low J Ds).W0 (m.bJ J u)) ∅ 0)) ∂m.P ≤ ENNReal.ofReal (ZZ 𝒲 * Real.log (ZZ (m.WW₀ v) / ZZ 𝒲)) := by
  have G0 := m.WW₀_gw v
  have h := jen_log (P := m.P) (f := zu J Ds 𝒲) (f₀ := zu J Ds (m.WW₀ v)) G.zu_meas G0.zu_meas (fun u => G.zu_pos u) (fun u => by
    refine (ENNReal.ofReal_le_ofReal_iff (G0.zu_pos u).le).1 ?_
    rw [G.zu_eq, G0.zu_eq]; exact lintegral_mono fun σ => G.le _) G.ZZ_pos G0.ZZ_pos (G.int_z hJ) (G0.int_z hJ)
  refine le_trans (le_of_eq (lintegral_congr fun u => ?_)) h
  rw [← zu0_eq hJ, Fr0, Fr0, Real.log_div (G0.zu_pos u).ne' (G.zu_pos u).ne']
  congr 2; ring

include G in
/-- 粗界中的自由能。 -/
lemma GW.int_F (hJ : J ≤ m.s.J) : ∫⁻ u, ENNReal.ofReal (zu J Ds 𝒲 u * Fr (Wu J Ds 𝒲 u) ∅ 0) ∂m.P ≤ ENNReal.ofReal (ZZ 𝒲 * Real.log (1 / ZZ 𝒲)) := by
  have h := jen_log (P := m.P) (f := zu J Ds 𝒲) (f₀ := fun _ => 1) G.zu_meas measurable_const (fun u => G.zu_pos u) (fun u => G.zu_le u) G.ZZ_pos one_pos (G.int_z hJ) (by simp)
  refine le_trans (le_of_eq (lintegral_congr fun u => ?_)) h
  rw [Fr0, one_div, Real.log_inv]

end

end Md

end FC

end Flow

end ConformalPhi4
