/-
**有截断时的 Ward 恒等式**（命题 12.1 证明中的恒等式，紧支向量场）。
-/
import ConformalPhi4.WardCut2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ward1

open Flow.FC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- 紧支向量场 `ξ`，`div ξ = 3σ`；`χ = 1` 于 `ξ`、`σ` 的支集。 -/
structure VF (ξ : Fin 3 → E3 → ℝ) (σ χ : E3 → ℝ) : Prop where
  smooth : ∀ ν, ContDiff ℝ 1 (ξ ν)
  cs : ∀ ν, HasCompactSupport (ξ ν)
  σc : Continuous σ
  σs : HasCompactSupport σ
  div : ∀ x, ∑ ν, fderiv ℝ (ξ ν) x (Pi.single ν 1) = 3 * σ x
  one : ∀ x, χ x ≠ 1 → σ x = 0 ∧ ∀ ν, ξ ν x = 0

/-- `Σ_n (nΔ - 3) a_n H_n`。 -/
def NN (Δ g μ c t : ℝ) : ℝ := (4 * Δ - 3) * (g * (t ^ 4 - 6 * c * t ^ 2 + 3 * c ^ 2)) + (2 * Δ - 3) * (μ * (t ^ 2 - c))

lemma NN_cont (Δ g μ c : ℝ) : Continuous (NN Δ g μ c) := by unfold NN; fun_prop

variable {ξ : Fin 3 → E3 → ℝ} {σ : E3 → ℝ} {C₀ : Sm} {j χ : E3 → ℝ} {Δ g μ c : ℝ} {φ : Ω → Sm}

namespace VF

variable (hv : VF ξ σ χ)

include hv

lemma bcξ (ν : Fin 3) : BC (ξ ν) := BC.ofCont (hv.smooth ν).continuous (hv.cs ν)
lemma bcσ : BC σ := BC.ofCont hv.σc hv.σs
lemma bcτ : BC fun x => Δ * σ x := hv.bcσ.const_mul Δ

/-- 对空间的分部积分。 -/
lemma space (ψ : Sm) : ∫ x, χ x * (v1 g μ c ((ψ : E3 → ℝ) x) * XX ξ (fun x => Δ * σ x) ψ x) =
    (∫ x, σ x * NN Δ g μ c ((ψ : E3 → ℝ) x)) + Δ * c * ∫ x, σ x * v2 g μ c ((ψ : E3 → ℝ) x) := by
  have hψ := sm_cont ψ
  have hdψ : ∀ ν, Continuous (pd ν ψ : E3 → ℝ) := fun ν => sm_cont _
  have c0 := (v0_cont g μ c).comp hψ
  have c1 := (v1_cont g μ c).comp hψ
  have c2 := (v2_cont g μ c).comp hψ
  have hdiff : ∀ x, HasFDerivAt (fun x => v0 g μ c ((ψ : E3 → ℝ) x)) (v1 g μ c ((ψ : E3 → ℝ) x) • fderiv ℝ (ψ : E3 → ℝ) x) x :=
    fun x => (v0_deriv g μ c _).comp_hasFDerivAt x (sm_diff ψ x).hasFDerivAt
  have hfd : ∀ ν x, fderiv ℝ (fun x => v0 g μ c ((ψ : E3 → ℝ) x)) x (Pi.single ν 1) = v1 g μ c ((ψ : E3 → ℝ) x) * (pd ν ψ : E3 → ℝ) x :=
    fun ν x => by rw [(hdiff x).fderiv]; rfl
  have hξd : ∀ ν, Continuous fun x => fderiv ℝ (ξ ν) x (Pi.single ν 1) := fun ν =>
    ((hv.smooth ν).continuous_fderiv (by simp)).clm_apply continuous_const
  have hξs : ∀ ν, HasCompactSupport fun x => fderiv ℝ (ξ ν) x (Pi.single ν 1) := fun ν => (hv.cs ν).fderiv_apply (𝕜 := ℝ) _
  have iA : ∀ ν, Integrable fun x => ξ ν x * (v1 g μ c ((ψ : E3 → ℝ) x) * (pd ν ψ : E3 → ℝ) x) := fun ν =>
    int_bc (hv.bcξ ν) (c1.mul (hdψ ν))
  have iB : ∀ ν, Integrable fun x => fderiv ℝ (ξ ν) x (Pi.single ν 1) * v0 g μ c ((ψ : E3 → ℝ) x) := fun ν =>
    int_bc (BC.ofCont (hξd ν) (hξs ν)) c0
  have ibp1 : ∀ ν, ∫ x, ξ ν x * (v1 g μ c ((ψ : E3 → ℝ) x) * (pd ν ψ : E3 → ℝ) x) =
      -∫ x, fderiv ℝ (ξ ν) x (Pi.single ν 1) * v0 g μ c ((ψ : E3 → ℝ) x) := fun ν => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ξ ν)
      (g := fun x => v0 g μ c ((ψ : E3 → ℝ) x)) (v := Pi.single ν 1) (iB ν)
      (by simp only [hfd]; exact iA ν) (int_bc (hv.bcξ ν) c0)
      (fun x _ => ((hv.smooth ν).differentiable (by simp)) x) (fun x _ => (hdiff x).differentiableAt)
    simpa only [hfd] using this
  have e1 : ∀ x, χ x * (v1 g μ c ((ψ : E3 → ℝ) x) * XX ξ (fun x => Δ * σ x) ψ x) =
      (∑ ν, ξ ν x * (v1 g μ c ((ψ : E3 → ℝ) x) * (pd ν ψ : E3 → ℝ) x)) +
        σ x * (Δ * ((ψ : E3 → ℝ) x * v1 g μ c ((ψ : E3 → ℝ) x))) := by
    intro x
    by_cases hx : χ x = 1
    · rw [hx, one_mul, XX, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
    · obtain ⟨h1, h2⟩ := hv.one x hx
      simp only [XX, h1, h2]; simp
  simp only [e1]
  have i3 : Integrable fun x => σ x * (Δ * ((ψ : E3 → ℝ) x * v1 g μ c ((ψ : E3 → ℝ) x))) :=
    int_bc hv.bcσ (continuous_const.mul (hψ.mul c1))
  rw [integral_add (integrable_finsetSum _ fun ν _ => iA ν) i3, integral_finsetSum _ fun ν _ => iA ν]
  simp only [ibp1]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun ν _ => iB ν]
  have e2 : ∀ x, ∑ ν, fderiv ℝ (ξ ν) x (Pi.single ν 1) * v0 g μ c ((ψ : E3 → ℝ) x) = σ x * (3 * v0 g μ c ((ψ : E3 → ℝ) x)) := fun x => by
    rw [← Finset.sum_mul, hv.div]; ring
  simp only [e2]
  have i4 : Integrable fun x => σ x * (3 * v0 g μ c ((ψ : E3 → ℝ) x)) := int_bc hv.bcσ (continuous_const.mul c0)
  have i5 : Integrable fun x => σ x * NN Δ g μ c ((ψ : E3 → ℝ) x) := int_bc hv.bcσ ((NN_cont Δ g μ c).comp hψ)
  have i6 : Integrable fun x => σ x * v2 g μ c ((ψ : E3 → ℝ) x) := int_bc hv.bcσ c2
  have e3 := integral_add i4.neg i3
  simp only [Pi.neg_apply] at e3
  have e4 := integral_add i5 (i6.const_mul (Δ * c))
  rw [← integral_neg, ← e3, ← integral_const_mul]
  refine Eq.trans ?_ e4
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [NN, v0, v1, v2]; ring

end VF

/-- 两个变量的可积性。 -/
lemma int2 {w w' : E3 → ℝ} (hw : BC w) (hw' : BC w') {F : E3 × E3 → ℝ} (hF : Measurable F)
    (hb : ∀ R : ℝ, ∃ M, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |F (x, y)| ≤ M) :
    Integrable (fun q : E3 × E3 => w q.1 * (w' q.2 * F q)) (volume.prod volume) := by
  obtain ⟨R, hR⟩ := hw.supp
  obtain ⟨R', hR'⟩ := hw'.supp
  obtain ⟨M, hM⟩ := hb (max R R')
  have h1 : Integrable (fun q : E3 × E3 => w q.1 * w' q.2) (volume.prod volume) := hw.integrable.mul_prod hw'.integrable
  refine (h1.norm.const_mul |M|).mono' (((hw.meas.comp measurable_fst).mul ((hw'.meas.comp measurable_snd).mul hF)).aestronglyMeasurable)
    (ae_of_all _ fun q => ?_)
  obtain ⟨x, y⟩ := q
  simp only [Real.norm_eq_abs]
  by_cases hx : ‖x‖ ≤ R
  · by_cases hy : ‖y‖ ≤ R'
    · have h2 := (hM x y (hx.trans (le_max_left _ _)) (hy.trans (le_max_right _ _))).trans (le_abs_self M)
      have e : w x * (w' y * F (x, y)) = F (x, y) * (w x * w' y) := by ring
      rw [e, abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    · rw [hR' y (not_le.1 hy)]; simp
  · rw [hR x (not_le.1 hx)]; simp

/-- `K(x,y)` 连续。 -/
lemma KK_cont {τ : E3 → ℝ} (hξ : ∀ ν, Continuous (ξ ν)) (hτ : Continuous τ) :
    Continuous fun q : E3 × E3 => (KK ξ τ C₀ q.1 : E3 → ℝ) q.2 := by
  simp only [KK_apply]
  have h1 : ∀ f : Sm, Continuous fun q : E3 × E3 => (f : E3 → ℝ) (q.1 - q.2) := fun f => (sm_cont f).comp (continuous_fst.sub continuous_snd)
  exact (continuous_finsetSum _ fun ν _ => ((hξ ν).comp continuous_fst).mul (h1 _)).add ((hτ.comp continuous_fst).mul (h1 _))

lemma cont_bd {F : E3 × E3 → ℝ} (hF : Continuous F) (R : ℝ) : ∃ M, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |F (x, y)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3 × E3) R).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨M, fun x y hx hy => hM (x, y) ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le hx hy

/-- 交换两个空间积分。 -/
lemma swap2 {w w' : E3 → ℝ} (hw : BC w) (hw' : BC w') {F : E3 × E3 → ℝ} (hF : Measurable F)
    (hb : ∀ R : ℝ, ∃ M, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |F (x, y)| ≤ M) :
    ∫ x, w x * ∫ y, w' y * F (x, y) = ∫ y, w' y * ∫ x, w x * F (x, y) := by
  have h1 := integral_integral_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
    (f := fun x y => w x * (w' y * F (x, y))) (int2 hw hw' hF hb)
  simp only [integral_const_mul] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only; ring

/-- `D(x,y) = K(x,y) + K(y,x)`。 -/
noncomputable def DD (ξ : Fin 3 → E3 → ℝ) (τ : E3 → ℝ) (C₀ : Sm) (x y : E3) : ℝ := (KK ξ τ C₀ x : E3 → ℝ) y + (KK ξ τ C₀ y : E3 → ℝ) x

lemma UM.meas_E {h : Ω → E3 → ℝ} (hh : UM P h) : Measurable fun y => ∫ ω, h ω y ∂P := by
  have h1 : Measurable fun q : E3 × Ω => h q.2 q.1 := hh.meas.comp measurable_swap
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma um_Kint {H : Ω → E3 → ℝ} (hH : UM P H) {τ : E3 → ℝ} (hξc : ∀ ν, Continuous (ξ ν)) (hτc : Continuous τ)
    (hξ : ∀ ν, BC (ξ ν)) (hτ : BC τ) (hχ : BC χ) :
    UM P fun ω x => ∫ y, χ y * (KK ξ τ C₀ x : E3 → ℝ) y * H ω y := by
  have hK := KK_cont (C₀ := C₀) hξc hτc
  choose Rξ hRξ using fun ν => (hξ ν).supp
  obtain ⟨Rτ, hRτ⟩ := hτ.supp
  obtain ⟨Rχ, hRχ⟩ := hχ.supp
  set R := max (max (Rξ 0) (max (Rξ 1) (Rξ 2))) (max Rτ Rχ) with hR
  obtain ⟨M, hM⟩ := cont_bd hK R
  have hKz : ∀ x y, R < ‖x‖ → (KK ξ τ C₀ x : E3 → ℝ) y = 0 := by
    intro x y hx
    have a0 : ξ 0 x = 0 := hRξ 0 x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)
    have a1 : ξ 1 x = 0 := hRξ 1 x (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt hx)
    have a2 : ξ 2 x = 0 := hRξ 2 x (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt hx)
    have a3 : τ x = 0 := hRτ x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)
    rw [KK_apply, Fin.sum_univ_three, a0, a1, a2, a3]; simp
  have hw : BC fun y => |M| * |χ y| := by
    obtain ⟨A, hA⟩ := hχ.bd
    exact BC.const_mul ⟨hχ.meas.abs, ⟨A, fun y => by rw [abs_abs]; exact hA y⟩, ⟨Rχ, fun y hy => by rw [hRχ y hy, abs_zero]⟩⟩ _
  have hW : Measurable (Function.uncurry fun x y => χ y * (KK ξ τ C₀ x : E3 → ℝ) y) := (hχ.meas.comp measurable_snd).mul hK.measurable
  refine hH.int hW hw fun x y => ?_
  by_cases hy : ‖y‖ ≤ R
  · rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hx : ‖x‖ ≤ R
    · exact (hM x y hx hy).trans (le_abs_self _)
    · rw [hKz x y (not_le.1 hx), abs_zero]; exact abs_nonneg _
  · rw [hRχ y (((le_max_right _ _).trans (le_max_right _ _)).trans_lt (not_le.1 hy))]; simp

lemma um_V1 (h : GF P φ C₀) {τ : E3 → ℝ} (hξc : ∀ ν, Continuous (ξ ν)) (hτc : Continuous τ) (hξ : ∀ ν, BC (ξ ν)) (hτ : BC τ)
    (hχ : BC χ) : UM P fun ω x => V1 χ g μ c (φ ω) (KK ξ τ C₀ x) := by
  refine (um_Kint (C₀ := C₀) (um_v1 (g := g) (μ := μ) (c := c) h) hξc hτc hξ hτ hχ).congr fun ω x => ?_
  rw [V1]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only; ring

lemma um_J {τ : E3 → ℝ} (hξc : ∀ ν, Continuous (ξ ν)) (hτc : Continuous τ) (hξ : ∀ ν, BC (ξ ν)) (hτ : BC τ)
    (hj : BC j) : UM P fun _ x => Jf j (KK ξ τ C₀ x) := by
  refine (um_Kint (C₀ := C₀) (UM.const (P := P) 1) hξc hτc hξ hτ hj).congr fun ω x => ?_
  rw [Jf]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only; ring

lemma int2L {w w' : E3 → ℝ} (hw : BC w) (hw' : BC w') {F : E3 × E3 → ℝ} (hF : Measurable F)
    (hb : ∀ R : ℝ, ∃ M, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |F (x, y)| ≤ M) : Integrable fun x => w x * ∫ y, w' y * F (x, y) := by
  have := (int2 hw hw' hF hb).integral_prod_left
  simpa only [integral_const_mul] using this

/-- 对称化。 -/
lemma sym2 (hχ : BC χ) {v : E3 → ℝ} (hv : Continuous v) {K : E3 × E3 → ℝ} (hK : Continuous K) :
    ∫ x, χ x * (v x * ∫ y, χ y * (v y * (K (x, y) + K (y, x)))) = 2 * ∫ x, χ x * (v x * ∫ y, χ y * (v y * K (x, y))) := by
  have hF1c : Continuous fun q : E3 × E3 => v q.1 * v q.2 * K q := ((hv.comp continuous_fst).mul (hv.comp continuous_snd)).mul hK
  have hF2c : Continuous fun q : E3 × E3 => v q.1 * v q.2 * K (q.2, q.1) :=
    ((hv.comp continuous_fst).mul (hv.comp continuous_snd)).mul (hK.comp continuous_swap)
  have k1 : ∀ x, Continuous fun y => v x * v y * K (x, y) := fun x => (continuous_const.mul hv).mul (hK.comp (continuous_const.prodMk continuous_id))
  have k2 : ∀ x, Continuous fun y => v x * v y * K (y, x) := fun x => (continuous_const.mul hv).mul (hK.comp (continuous_id.prodMk continuous_const))
  have c1 : ∀ x, χ x * (v x * ∫ y, χ y * (v y * (K (x, y) + K (y, x)))) =
      χ x * (∫ y, χ y * (v x * v y * K (x, y))) + χ x * ∫ y, χ y * (v x * v y * K (y, x)) := fun x => by
    have e := integral_add (f := fun y => χ y * (v x * v y * K (x, y))) (g := fun y => χ y * (v x * v y * K (y, x)))
      (int_bc hχ (k1 x)) (int_bc hχ (k2 x))
    rw [← mul_add, ← e, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only; ring
  have c2 : ∀ x, χ x * (v x * ∫ y, χ y * (v y * K (x, y))) = χ x * ∫ y, χ y * (v x * v y * K (x, y)) := fun x => by
    rw [← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only; ring
  simp only [c1, c2]
  refine (integral_add (int2L hχ hχ hF1c.measurable (cont_bd hF1c)) (int2L hχ hχ hF2c.measurable (cont_bd hF2c))).trans ?_
  rw [swap2 hχ hχ hF2c.measurable (cont_bd hF2c), two_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only; ring

/-- **命题 12.1（有截断时的精确 Ward 恒等式）。** `P` 是协方差 `C₀(x-y)` 的高斯测度，密度 `e^{-V}`，
`V = ∫ χ {g :φ⁴:_c + μ :φ²:_c}`。`X_x = ξ·∂φ + Δσφ`，`D(x,y) = E[X_x φ(y)] + E[X_y φ(x)]`，`V' = χ v'(φ)`。 -/
theorem ward_cut (h : GF P φ C₀) (hv : VF ξ σ χ) (hj : BC j) (hχ : BC χ) (hχ0 : ∀ y, 0 ≤ χ y) (hg : 0 < g) :
    ∫ ω, Gf j χ g μ c (φ ω) * (∫ x, j x * XX ξ (fun x => Δ * σ x) (φ ω) x) ∂P =
      ∫ ω, Gf j χ g μ c (φ ω) * (∫ x, σ x * NN Δ g μ c ((φ ω : E3 → ℝ) x)) ∂P
      + Δ * (c - (C₀ : E3 → ℝ) 0) * ∫ ω, Gf j χ g μ c (φ ω) * (∫ x, σ x * v2 g μ c ((φ ω : E3 → ℝ) x)) ∂P
      + 1 / 2 * (∫ x, j x * ∫ y, j y * DD ξ (fun x => Δ * σ x) C₀ x y) * ∫ ω, Gf j χ g μ c (φ ω) ∂P
      - (∫ x, j x * ∫ y, χ y * (DD ξ (fun x => Δ * σ x) C₀ x y * ∫ ω, Gf j χ g μ c (φ ω) * v1 g μ c ((φ ω : E3 → ℝ) y) ∂P))
      + 1 / 2 * ∫ ω, Gf j χ g μ c (φ ω) * (∫ x, χ x * (v1 g μ c ((φ ω : E3 → ℝ) x) *
          ∫ y, χ y * (v1 g μ c ((φ ω : E3 → ℝ) y) * DD ξ (fun x => Δ * σ x) C₀ x y))) ∂P := by
  set τ : E3 → ℝ := fun x => Δ * σ x with hτdef
  have hξ := hv.bcξ
  have hτ : BC τ := hv.bcτ
  have hξc : ∀ ν, Continuous (ξ ν) := fun ν => (hv.smooth ν).continuous
  have hτc : Continuous τ := continuous_const.mul hv.σc
  have hK := KK_cont (C₀ := C₀) hξc hτc
  have hG := um_G h hj hχ hχ0 hg (μ := μ) (c := c)
  have hV := um_V1 h hξc hτc hξ hτ hχ (g := g) (μ := μ) (c := c)
  have hX := um_X h hξ hτ
  have hv1 := um_v1 h (g := g) (μ := μ) (c := c)
  have hv2 := um_v2 h (g := g) (μ := μ) (c := c)
  have hGv := hG.mul hv1
  set G : Ω → ℝ := fun ω => Gf j χ g μ c (φ ω) with hGdef
  set K : E3 → E3 → ℝ := fun x y => (KK ξ τ C₀ x : E3 → ℝ) y with hKdef
  set E1 : E3 → ℝ := fun y => ∫ ω, G ω * v1 g μ c ((φ ω : E3 → ℝ) y) ∂P with hE1
  set e0 : ℝ := ∫ ω, G ω ∂P with he0
  have hE1m : Measurable E1 := hGv.meas_E
  obtain ⟨ME, hME⟩ := hGv.bd_E
  have hKm : Measurable fun q : E3 × E3 => K q.1 q.2 := hK.measurable
  -- `K(x,y) E1(x)`、`K(x,y) E1(y)`
  have hF1 : ∀ R : ℝ, ∃ M, ∀ x y : E3, ‖x‖ ≤ R → ‖y‖ ≤ R → |K x y * E1 x| ≤ M := fun R => by
    obtain ⟨M, hM⟩ := cont_bd hK R
    exact ⟨|M| * ME, fun x y hx hy => by
      rw [abs_mul]; exact mul_le_mul ((hM x y hx hy).trans (le_abs_self _)) (hME x) (abs_nonneg _) (abs_nonneg _)⟩
  -- 1. 左边
  have L1 : ∫ ω, G ω * (∫ x, j x * XX ξ τ (φ ω) x) ∂P = ∫ x, j x * (Jf j (KK ξ τ C₀ x) * e0 - ∫ y, χ y * (K x y * E1 y)) := by
    have a1 : ∫ ω, G ω * (∫ x, j x * XX ξ τ (φ ω) x) ∂P = ∫ ω, (∫ x, j x * (XX ξ τ (φ ω) x * G ω)) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only; ring
    rw [a1, (hX.mul hG).swap hj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    congr 1
    rw [ibpA h hξ hτ hj hχ hχ0 hg hV x]
    have a2 : ∀ ω, Gf j χ g μ c (φ ω) * (Jf j (KK ξ τ C₀ x) - V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) =
        Jf j (KK ξ τ C₀ x) * G ω - ∫ y, (χ y * K x y) * (G ω * v1 g μ c ((φ ω : E3 → ℝ) y)) := fun ω => by
      rw [mul_sub, V1, ← integral_const_mul, mul_comm (Gf j χ g μ c (φ ω))]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hKdef, hGdef]; ring
    simp only [a2]
    have hw : BC fun y => χ y * K x y := hχ.mul_cont (sm_cont _)
    rw [integral_sub ((hG.integrable 0).const_mul _) (hGv.int_int hw), integral_const_mul, hGv.swap hw]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hE1]; ring
  -- 2. `E[X_x v'(φ(x)) G]` 对 `x` 积分
  set S : Ω → ℝ := fun ω => ∫ x, χ x * (v1 g μ c ((φ ω : E3 → ℝ) x) * V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) with hS
  have hKd : ∀ x, K x x = Δ * σ x * (C₀ : E3 → ℝ) 0 := fun x => by
    simp only [hKdef, KK_apply, sub_self, h.d0, mul_zero, Finset.sum_const_zero, zero_add, hτdef]
  have hσχ : ∀ x, χ x * σ x = σ x := fun x => by
    by_cases hx : χ x = 1
    · rw [hx, one_mul]
    · rw [(hv.one x hx).1, mul_zero]
  have B1 : ∫ ω, G ω * ((∫ x, σ x * NN Δ g μ c ((φ ω : E3 → ℝ) x)) + Δ * c * ∫ x, σ x * v2 g μ c ((φ ω : E3 → ℝ) x)) ∂P =
      (∫ x, χ x * (Jf j (KK ξ τ C₀ x) * E1 x)) - ∫ ω, G ω * S ω ∂P +
        Δ * (C₀ : E3 → ℝ) 0 * ∫ ω, G ω * (∫ x, σ x * v2 g μ c ((φ ω : E3 → ℝ) x)) ∂P := by
    have b1 : ∫ ω, G ω * ((∫ x, σ x * NN Δ g μ c ((φ ω : E3 → ℝ) x)) + Δ * c * ∫ x, σ x * v2 g μ c ((φ ω : E3 → ℝ) x)) ∂P =
        ∫ ω, (∫ x, χ x * (XX ξ τ (φ ω) x * (G ω * v1 g μ c ((φ ω : E3 → ℝ) x)))) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      rw [← hv.space, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only; ring
    rw [b1, (hX.mul hGv).swap hχ]
    have hJ : UM P fun _ x => Jf j (KK ξ τ C₀ x) := um_J hξc hτc hξ hτ hj
    have T1 : UM P fun ω x => Jf j (KK ξ τ C₀ x) * (G ω * v1 g μ c ((φ ω : E3 → ℝ) x)) := hJ.mul hGv
    have T2 : UM P fun ω x => G ω * (v1 g μ c ((φ ω : E3 → ℝ) x) * V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) := hG.mul (hv1.mul hV)
    have T3 : UM P fun ω x => σ x * (Δ * (C₀ : E3 → ℝ) 0 * (G ω * v2 g μ c ((φ ω : E3 → ℝ) x))) :=
      ((hG.mul hv2).const_mul _).mul_fun hv.bcσ
    have b2 : ∀ x, ∫ ω, XX ξ τ (φ ω) x * (G ω * v1 g μ c ((φ ω : E3 → ℝ) x)) ∂P =
        ∫ ω, Jf j (KK ξ τ C₀ x) * (G ω * v1 g μ c ((φ ω : E3 → ℝ) x)) ∂P -
          ∫ ω, G ω * (v1 g μ c ((φ ω : E3 → ℝ) x) * V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) ∂P +
          ∫ ω, σ x * (Δ * (C₀ : E3 → ℝ) 0 * (G ω * v2 g μ c ((φ ω : E3 → ℝ) x))) ∂P := fun x => by
      have e5 := integral_add ((T1.integrable x).sub (T2.integrable x)) (T3.integrable x)
      simp only [Pi.sub_apply] at e5
      rw [ibpB h hξ hτ hj hχ hχ0 hg hV x, ← integral_sub (T1.integrable x) (T2.integrable x)]
      refine Eq.trans ?_ e5
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have := hKd x
      simp only [hKdef] at this
      simp only [hGdef, this]; ring
    have b3 : ∀ x, χ x * ∫ ω, XX ξ τ (φ ω) x * (G ω * v1 g μ c ((φ ω : E3 → ℝ) x)) ∂P =
        χ x * (∫ ω, Jf j (KK ξ τ C₀ x) * (G ω * v1 g μ c ((φ ω : E3 → ℝ) x)) ∂P) -
          χ x * (∫ ω, G ω * (v1 g μ c ((φ ω : E3 → ℝ) x) * V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) ∂P) +
          χ x * ∫ ω, σ x * (Δ * (C₀ : E3 → ℝ) 0 * (G ω * v2 g μ c ((φ ω : E3 → ℝ) x))) ∂P := fun x => by rw [b2 x]; ring
    refine (integral_congr_ae (ae_of_all _ b3)).trans ?_
    have e6 := integral_add ((T1.int_E hχ).sub (T2.int_E hχ)) (T3.int_E hχ)
    simp only [Pi.sub_apply] at e6
    rw [e6, integral_sub (T1.int_E hχ) (T2.int_E hχ), ← T2.swap hχ, ← T3.swap hχ]
    simp only [integral_const_mul]
    congr 1
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hS]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only; ring
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [← mul_assoc, hσχ]; ring
  -- 3. 对称化
  have C1 : ∫ x, j x * ∫ y, j y * DD ξ τ C₀ x y = 2 * ∫ x, j x * Jf j (KK ξ τ C₀ x) := by
    have hF' : Measurable fun q : E3 × E3 => K q.2 q.1 := hKm.comp measurable_swap
    have hb' : ∀ R : ℝ, ∃ M, ∀ x y : E3, ‖x‖ ≤ R → ‖y‖ ≤ R → |K y x| ≤ M := fun R => by
      obtain ⟨M, hM⟩ := cont_bd hK R; exact ⟨M, fun x y hx hy => hM y x hy hx⟩
    have c1 : ∀ x, j x * ∫ y, j y * DD ξ τ C₀ x y = j x * Jf j (KK ξ τ C₀ x) + j x * ∫ y, j y * K y x := fun x => by
      rw [← mul_add, Jf, ← integral_add (int_bc hj (sm_cont _)) (int_bc hj (hK.comp (continuous_id.prodMk continuous_const)) (f := fun y => K y x))]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [DD, hKdef]; ring
    refine (integral_congr_ae (ae_of_all _ c1)).trans ?_
    refine (integral_add (int2L hj hj hKm (cont_bd hK)) (int2L hj hj hF' hb')).trans ?_
    rw [swap2 hj hj (F := fun q : E3 × E3 => K q.2 q.1) hF' hb', two_mul]
    rfl
  have C2 : ∀ ω, ∫ x, χ x * (v1 g μ c ((φ ω : E3 → ℝ) x) * ∫ y, χ y * (v1 g μ c ((φ ω : E3 → ℝ) y) * DD ξ τ C₀ x y)) = 2 * S ω := by
    intro ω
    have := sym2 hχ (v := fun x => v1 g μ c ((φ ω : E3 → ℝ) x)) ((v1_cont g μ c).comp (sm_cont _)) hK
    exact this
  have C3 : ∫ x, j x * ∫ y, χ y * (DD ξ τ C₀ x y * E1 y) =
      (∫ x, j x * (∫ y, χ y * (K x y * E1 y))) + ∫ x, χ x * (Jf j (KK ξ τ C₀ x) * E1 x) := by
    have m1 : Measurable fun q : E3 × E3 => K q.1 q.2 * E1 q.2 := hKm.mul (hE1m.comp measurable_snd)
    have m2 : Measurable fun q : E3 × E3 => K q.2 q.1 * E1 q.2 := (hKm.comp measurable_swap).mul (hE1m.comp measurable_snd)
    have hb1 : ∀ R : ℝ, ∃ M, ∀ x y : E3, ‖x‖ ≤ R → ‖y‖ ≤ R → |K x y * E1 y| ≤ M := fun R => by
      obtain ⟨M, hM⟩ := cont_bd hK R
      exact ⟨|M| * ME, fun x y hx hy => by
        rw [abs_mul]; exact mul_le_mul ((hM x y hx hy).trans (le_abs_self _)) (hME y) (abs_nonneg _) (abs_nonneg _)⟩
    have hb2 : ∀ R : ℝ, ∃ M, ∀ x y : E3, ‖x‖ ≤ R → ‖y‖ ≤ R → |K y x * E1 y| ≤ M := fun R => by
      obtain ⟨M, hM⟩ := hF1 R; exact ⟨M, fun x y hx hy => hM y x hy hx⟩
    have iχ : ∀ {F : E3 → ℝ}, Continuous F → Integrable fun y => χ y * (F y * E1 y) := fun hF => by
      refine (hχ.mul_bd (hF.measurable.mul hE1m) fun R => ?_).integrable
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn hF.continuousOn
      exact ⟨|M| * ME, fun y hy => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul ((hM y (by simpa using hy)).trans (le_abs_self _)) (hME y) (abs_nonneg _) (abs_nonneg _)⟩
    have c1 : ∀ x, j x * ∫ y, χ y * (DD ξ τ C₀ x y * E1 y) =
        j x * (∫ y, χ y * (K x y * E1 y)) + j x * ∫ y, χ y * (K y x * E1 y) := fun x => by
      have e := integral_add (f := fun y => χ y * (K x y * E1 y)) (g := fun y => χ y * (K y x * E1 y))
        (iχ (sm_cont (KK ξ τ C₀ x))) (iχ (F := fun y => K y x) (hK.comp (continuous_id.prodMk continuous_const)))
      rw [← mul_add, ← e]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [DD, hKdef, Function.comp]; ring
    refine (integral_congr_ae (ae_of_all _ c1)).trans ?_
    refine (integral_add (int2L hj hχ m1 hb1) (int2L hj hχ m2 hb2)).trans ?_
    rw [swap2 hj hχ m2 hb2]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    congr 1
    rw [Jf, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hKdef]; ring
  -- 4. 合并
  have hKE : Measurable fun q : E3 × E3 => K q.1 q.2 * E1 q.2 := hKm.mul (hE1m.comp measurable_snd)
  have hKEb : ∀ R : ℝ, ∃ M, ∀ x y : E3, ‖x‖ ≤ R → ‖y‖ ≤ R → |K x y * E1 y| ≤ M := fun R => by
    obtain ⟨M, hM⟩ := cont_bd hK R
    exact ⟨|M| * ME, fun x y hx hy => by
      rw [abs_mul]; exact mul_le_mul ((hM x y hx hy).trans (le_abs_self _)) (hME y) (abs_nonneg _) (abs_nonneg _)⟩
  have L2 : ∫ x, j x * (Jf j (KK ξ τ C₀ x) * e0 - ∫ y, χ y * (K x y * E1 y)) =
      e0 * (∫ x, j x * Jf j (KK ξ τ C₀ x)) - ∫ x, j x * ∫ y, χ y * (K x y * E1 y) := by
    have i1 : Integrable fun x => j x * Jf j (KK ξ τ C₀ x) := int2L hj hj hKm (cont_bd hK)
    rw [← integral_const_mul, ← integral_sub (i1.const_mul _) (int2L hj hχ hKE hKEb)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only; ring
  have hNN : UM P fun ω y => NN Δ g μ c ((φ ω : E3 → ℝ) y) := by
    refine ((((h.um.pow 4).const_mul ((4 * Δ - 3) * g)).add ((h.um.pow 2).const_mul ((2 * Δ - 3) * μ - (4 * Δ - 3) * g * 6 * c))).add
      (UM.const ((4 * Δ - 3) * g * 3 * c ^ 2 - (2 * Δ - 3) * μ * c))).congr fun ω y => ?_
    simp only [NN]; ring
  have iN : Integrable (fun ω => G ω * ∫ x, σ x * NN Δ g μ c ((φ ω : E3 → ℝ) x)) P := by
    refine ((hG.mul hNN).int_int hv.bcσ).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hGdef]; ring
  have i2 : Integrable (fun ω => G ω * ∫ x, σ x * v2 g μ c ((φ ω : E3 → ℝ) x)) P := by
    refine ((hG.mul hv2).int_int hv.bcσ).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hGdef]; ring
  have B0 : ∫ ω, G ω * ((∫ x, σ x * NN Δ g μ c ((φ ω : E3 → ℝ) x)) + Δ * c * ∫ x, σ x * v2 g μ c ((φ ω : E3 → ℝ) x)) ∂P =
      ∫ ω, G ω * (∫ x, σ x * NN Δ g μ c ((φ ω : E3 → ℝ) x)) ∂P +
        Δ * c * ∫ ω, G ω * (∫ x, σ x * v2 g μ c ((φ ω : E3 → ℝ) x)) ∂P := by
    rw [← integral_const_mul, ← integral_add iN (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only; ring
  have S2 : ∫ ω, G ω * (∫ x, χ x * (v1 g μ c ((φ ω : E3 → ℝ) x) *
      ∫ y, χ y * (v1 g μ c ((φ ω : E3 → ℝ) y) * DD ξ τ C₀ x y))) ∂P = 2 * ∫ ω, G ω * S ω ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [C2]; ring
  have L3 := L1.trans L2
  rw [B0] at B1
  change _ = _ + _ + 1 / 2 * (∫ x, j x * ∫ y, j y * DD ξ τ C₀ x y) * e0 - (∫ x, j x * ∫ y, χ y * (DD ξ τ C₀ x y * E1 y)) + 1 / 2 * _
  rw [S2, C1, C3]
  linarith

end Ward1

end ConformalPhi4
