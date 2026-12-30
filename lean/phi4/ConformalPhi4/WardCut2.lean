/-
Ward 恒等式，第二部分：对 `X_x = ξ(x)·∂φ(x) + τ(x) φ(x)` 分部积分，再对 `x` 积分、对称化。
-/
import ConformalPhi4.WardCut

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Ward1

open Flow.FC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- 参数的积分算子保持 `UM`。 -/
lemma UM.int {h : Ω → E3 → ℝ} (hh : UM P h) {W : E3 → E3 → ℝ} (hW : Measurable (Function.uncurry W)) {w : E3 → ℝ}
    (hw : BC w) (hle : ∀ x y, |W x y| ≤ w y) : UM P fun ω x => ∫ y, W x y * h ω y := by
  have hm : Measurable fun q : Ω × E3 => ∫ y, W q.2 y * h q.1 y := by
    have h1 : Measurable fun q : (Ω × E3) × E3 => W q.1.2 q.2 * h q.1.1 q.2 :=
      (hW.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hh.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  obtain ⟨M, hM⟩ := hw.bd
  obtain ⟨R, hR⟩ := hw.supp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B : Set E3 := Metric.closedBall 0 R with hB
  have hBfin : volume B < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  refine ⟨hm, fun p => ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨1, fun y => by simp⟩
  obtain ⟨C, hC⟩ := hh.mom p
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : ∀ ω x, ‖∫ y, W x y * h ω y‖ₑ ^ p ≤ ENNReal.ofReal M ^ p * (volume B) ^ ((p : ℝ) - 1) * ∫⁻ y in B, ‖h ω y‖ₑ ^ p := by
    intro ω x
    have hmy : Measurable fun y => h ω y := hh.meas.comp (measurable_const.prodMk measurable_id)
    have a1 : ‖∫ y, W x y * h ω y‖ₑ ≤ ENNReal.ofReal M * ∫⁻ y in B, ‖h ω y‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul _ hmy.enorm, ← lintegral_indicator hBm]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, enorm_mul]
        gcongr
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hle x y).trans ((le_abs_self _).trans (hM y)))
      · have h2 : w y = 0 := hR y (by rwa [hB, Metric.mem_closedBall, dist_zero_right, not_le] at hy)
        have h3 : W x y = 0 := abs_nonpos_iff.1 ((hle x y).trans h2.le)
        rw [h3]; simp
    have a2 : ∫⁻ y in B, ‖h ω y‖ₑ ≤ (∫⁻ y in B, ‖h ω y‖ₑ ^ p) ^ (1 / (p : ℝ)) * (volume B) ^ (1 - 1 / (p : ℝ)) := by
      have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) (p := 1) (q := (p : ℝ≥0∞))
        (by exact_mod_cast hp) hmy.aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hp.ne') (by simp)] at this
      simpa using this
    calc ‖∫ y, W x y * h ω y‖ₑ ^ p ≤ (ENNReal.ofReal M * ((∫⁻ y in B, ‖h ω y‖ₑ ^ p) ^ (1 / (p : ℝ)) * (volume B) ^ (1 - 1 / (p : ℝ)))) ^ p := by
          gcongr; exact a1.trans (by gcongr)
      _ = _ := by
          rw [mul_pow, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast ((∫⁻ y in B, ‖h ω y‖ₑ ^ p) ^ (1 / (p : ℝ))),
            ← ENNReal.rpow_natCast ((volume B) ^ _), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          rw [one_div, inv_mul_cancel₀ hp'.ne', ENNReal.rpow_one]
          have : (1 - (p : ℝ)⁻¹) * p = p - 1 := by field_simp
          rw [this]; ring
  refine ⟨(ENNReal.ofReal M ^ p * (volume B) ^ ((p : ℝ) - 1) * (C * volume B)).toNNReal, fun x => ?_⟩
  have hfin : ENNReal.ofReal M ^ p * (volume B) ^ ((p : ℝ) - 1) * (C * volume B) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ?_)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hBfin.ne)
    exact ENNReal.rpow_ne_top_of_nonneg (by linarith [(by exact_mod_cast hp : (1 : ℝ) ≤ p)]) hBfin.ne
  rw [ENNReal.coe_toNNReal hfin]
  have hm3 : Measurable fun q : Ω × E3 => ‖h q.1 q.2‖ₑ ^ p := hh.meas.enorm.pow_const p
  calc ∫⁻ ω, ‖∫ y, W x y * h ω y‖ₑ ^ p ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal M ^ p * (volume B) ^ ((p : ℝ) - 1) * (∫⁻ y in B, ‖h ω y‖ₑ ^ p) ∂P := lintegral_mono fun ω => h1 ω x
    _ = ENNReal.ofReal M ^ p * (volume B) ^ ((p : ℝ) - 1) * ∫⁻ ω, (∫⁻ y in B, ‖h ω y‖ₑ ^ p) ∂P :=
        lintegral_const_mul _ hm3.lintegral_prod_right'
    _ = ENNReal.ofReal M ^ p * (volume B) ^ ((p : ℝ) - 1) * ∫⁻ y in B, (∫⁻ ω, ‖h ω y‖ₑ ^ p ∂P) := by
        rw [lintegral_lintegral_swap hm3.aemeasurable]
    _ ≤ ENNReal.ofReal M ^ p * (volume B) ^ ((p : ℝ) - 1) * ∫⁻ y in B, C := by
        gcongr with y; exact hC y
    _ = _ := by rw [setLIntegral_const]

/-- `y ↦ f(x - y)`。 -/
def refl (x : E3) (f : Sm) : Sm :=
  ⟨fun y => (f : E3 → ℝ) (x - y), show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => (f : E3 → ℝ) (x - y)) from
    (sm f).comp (contDiff_const.sub contDiff_id)⟩

/-- `K(x, ·) = E[X_x φ(·)]`。 -/
noncomputable def KK (ξ : Fin 3 → E3 → ℝ) (τ : E3 → ℝ) (C₀ : Sm) (x : E3) : Sm :=
  ∑ ν, ξ ν x • refl x (pd ν C₀) + τ x • refl x C₀

/-- `X_x = ξ(x)·∂φ(x) + τ(x) φ(x)`。 -/
noncomputable def XX (ξ : Fin 3 → E3 → ℝ) (τ : E3 → ℝ) (ψ : Sm) (x : E3) : ℝ :=
  ∑ ν, ξ ν x * (pd ν ψ : E3 → ℝ) x + τ x * (ψ : E3 → ℝ) x

variable {ξ : Fin 3 → E3 → ℝ} {τ : E3 → ℝ} {C₀ : Sm} {j χ : E3 → ℝ} {g μ c : ℝ} {φ : Ω → Sm}

lemma sum_ev {ι : Type*} (s : Finset ι) (f : ι → Sm) (y : E3) : ((∑ i ∈ s, f i : Sm) : E3 → ℝ) y = ∑ i ∈ s, (f i : E3 → ℝ) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

lemma KK_apply (x y : E3) : (KK ξ τ C₀ x : E3 → ℝ) y = ∑ ν, ξ ν x * (pd ν C₀ : E3 → ℝ) (x - y) + τ x * (C₀ : E3 → ℝ) (x - y) := by
  change ((∑ ν, ξ ν x • refl x (pd ν C₀) : Sm) : E3 → ℝ) y + τ x * (C₀ : E3 → ℝ) (x - y) = _
  rw [sum_ev]; rfl

section

variable (h : GF P φ C₀)

include h

lemma X_gauss (x : E3) : IsGaussianProcess (fun (t : Option E3) ω => t.elim (XX ξ τ (φ ω) x) fun y => (φ ω : E3 → ℝ) y) P := by
  classical
  refine h.gauss.of_isGaussianProcess fun s => ?_
  rcases s with _ | y
  · set I : Finset (Option (Fin 3) × E3) := (Finset.univ : Finset (Option (Fin 3))).image fun o => (o, x)
    have hI : ∀ o, (o, x) ∈ I := fun o => Finset.mem_image_of_mem _ (Finset.mem_univ o)
    refine ⟨I, ∑ ν, ξ ν x • ContinuousLinearMap.proj (R := ℝ) (⟨(some ν, x), hI _⟩ : I) +
      τ x • ContinuousLinearMap.proj (R := ℝ) (⟨(none, x), hI _⟩ : I), fun ω => ?_⟩
    simp only [Option.elim, XX, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, Finset.restrict, smul_eq_mul]
  · exact ⟨{(none, y)}, ContinuousLinearMap.proj (R := ℝ) (⟨(none, y), by simp⟩ : ({(none, y)} : Finset (Option (Fin 3) × E3))),
      fun ω => rfl⟩

lemma X_meas (hξ : ∀ ν, Measurable (ξ ν)) (hτ : Measurable τ) : Measurable (Function.uncurry fun ω x => XX ξ τ (φ ω) x) := by
  have h1 : ∀ ν, Measurable fun q : Ω × E3 => ξ ν q.2 * (pd ν (φ q.1) : E3 → ℝ) q.2 := fun ν =>
    ((hξ ν).comp measurable_snd).mul (h.umd ν).meas
  exact (Finset.measurable_sum _ fun ν _ => h1 ν).add ((hτ.comp measurable_snd).mul h.um.meas)

lemma um_X (hξ : ∀ ν, BC (ξ ν)) (hτ : BC τ) : UM P fun ω x => XX ξ τ (φ ω) x := by
  have h1 := (((h.umd 0).mul_fun (hξ 0)).add ((h.umd 1).mul_fun (hξ 1))).add ((h.umd 2).mul_fun (hξ 2)) |>.add
    (h.um.mul_fun hτ)
  refine h1.congr fun ω x => ?_
  rw [XX, Fin.sum_univ_three]

lemma X_mean (x : E3) : ∫ ω, XX ξ τ (φ ω) x ∂P = 0 := by
  have i1 : ∀ ν ∈ Finset.univ, Integrable (fun ω => ξ ν x * (pd ν (φ ω) : E3 → ℝ) x) P := fun ν _ => ((h.umd ν).integrable x).const_mul _
  simp only [XX]
  rw [integral_add (integrable_finsetSum _ i1) ((h.um.integrable x).const_mul _), integral_finsetSum _ i1]
  simp only [integral_const_mul, h.mean0, h.mean1, mul_zero, Finset.sum_const_zero, add_zero]

lemma X_cov (x y : E3) : ∫ ω, XX ξ τ (φ ω) x * (φ ω : E3 → ℝ) y ∂P = (KK ξ τ C₀ x : E3 → ℝ) y := by
  have ij : ∀ ν, Integrable (fun ω => (pd ν (φ ω) : E3 → ℝ) x * (φ ω : E3 → ℝ) y) P := fun ν => by
    have hA : HasGaussianLaw (fun ω => (pd ν (φ ω) : E3 → ℝ) x) P := h.gauss.hasGaussianLaw_eval (some ν, x)
    have hB : HasGaussianLaw (fun ω => (φ ω : E3 → ℝ) y) P := h.gauss.hasGaussianLaw_eval (none, y)
    exact hA.memLp_two.integrable_mul hB.memLp_two
  have i0 : Integrable (fun ω => (φ ω : E3 → ℝ) x * (φ ω : E3 → ℝ) y) P := by
    have hA : HasGaussianLaw (fun ω => (φ ω : E3 → ℝ) x) P := h.gauss.hasGaussianLaw_eval (none, x)
    have hB : HasGaussianLaw (fun ω => (φ ω : E3 → ℝ) y) P := h.gauss.hasGaussianLaw_eval (none, y)
    exact hA.memLp_two.integrable_mul hB.memLp_two
  have i1 : ∀ ν ∈ Finset.univ, Integrable (fun ω => ξ ν x * ((pd ν (φ ω) : E3 → ℝ) x * (φ ω : E3 → ℝ) y)) P := fun ν _ => (ij ν).const_mul _
  have e : ∀ ω, XX ξ τ (φ ω) x * (φ ω : E3 → ℝ) y = ∑ ν, ξ ν x * ((pd ν (φ ω) : E3 → ℝ) x * (φ ω : E3 → ℝ) y) +
      τ x * ((φ ω : E3 → ℝ) x * (φ ω : E3 → ℝ) y) := fun ω => by
    rw [XX, add_mul, Finset.sum_mul]; congr 1; · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  simp only [e]
  rw [integral_add (integrable_finsetSum _ i1) (i0.const_mul _), integral_finsetSum _ i1, KK_apply]
  simp only [integral_const_mul, h.cov00, h.cov10]

lemma X_meas_at (hξ : ∀ ν, Measurable (ξ ν)) (hτ : Measurable τ) (x : E3) : Measurable fun ω => XX ξ τ (φ ω) x :=
  (X_meas h hξ hτ).comp (measurable_id.prodMk measurable_const)

/-- `E[X_x G] = E[G (K_x(j) - V'(φ; K_x))]`。 -/
lemma ibpA (hξ : ∀ ν, BC (ξ ν)) (hτ : BC τ) (hj : BC j) (hχ : BC χ) (hχ0 : ∀ y, 0 ≤ χ y) (hg : 0 < g)
    (hV : UM P fun ω x => V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) (x : E3) :
    ∫ ω, XX ξ τ (φ ω) x * Gf j χ g μ c (φ ω) ∂P =
      ∫ ω, Gf j χ g μ c (φ ω) * (Jf j (KK ξ τ C₀ x) - V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) ∂P := by
  have hG := um_G h hj hχ hχ0 hg (μ := μ) (c := c)
  refine ibp h.meas (X_meas_at h (fun ν => (hξ ν).meas) hτ.meas x) (X_gauss h x) (X_mean h x) (X_cov h x)
    (F := Gf j χ g μ c) (F' := fun ψ => Gf j χ g μ c ψ * (Jf j (KK ξ τ C₀ x) - V1 χ g μ c ψ (KK ξ τ C₀ x)))
    (Gf_meas hj hχ) ((Gf_meas hj hχ).mul (measurable_const.sub (V1_meas hχ _))) (fun ψ => Gf_deriv hj hχ ψ _) ?_ ?_
  · exact ((um_X h hξ hτ).mul hG).integrable x
  · have : UM P fun ω _ => V1 χ g μ c (φ ω) (KK ξ τ C₀ x) := by
      refine ⟨((V1_meas hχ _).comp h.meas).comp measurable_fst, fun p => ?_⟩
      obtain ⟨C, hC⟩ := hV.mom p
      exact ⟨C, fun _ => hC x⟩
    exact (hG.mul ((UM.const _).sub this)).integrable x

/-- `E[X_x v'(φ(x)) G]`。 -/
lemma ibpB (hξ : ∀ ν, BC (ξ ν)) (hτ : BC τ) (hj : BC j) (hχ : BC χ) (hχ0 : ∀ y, 0 ≤ χ y) (hg : 0 < g)
    (hV : UM P fun ω x => V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) (x : E3) :
    ∫ ω, XX ξ τ (φ ω) x * (Gf j χ g μ c (φ ω) * v1 g μ c ((φ ω : E3 → ℝ) x)) ∂P =
      ∫ ω, (Gf j χ g μ c (φ ω) * (Jf j (KK ξ τ C₀ x) - V1 χ g μ c (φ ω) (KK ξ τ C₀ x)) * v1 g μ c ((φ ω : E3 → ℝ) x) +
        Gf j χ g μ c (φ ω) * (v2 g μ c ((φ ω : E3 → ℝ) x) * (KK ξ τ C₀ x : E3 → ℝ) x)) ∂P := by
  have hG := um_G h hj hχ hχ0 hg (μ := μ) (c := c)
  have m1 : Measurable fun ψ : Sm => v1 g μ c ((ψ : E3 → ℝ) x) := (v1_cont g μ c).measurable.comp (ev_meas_at x)
  have m2 : Measurable fun ψ : Sm => v2 g μ c ((ψ : E3 → ℝ) x) := (v2_cont g μ c).measurable.comp (ev_meas_at x)
  refine ibp h.meas (X_meas_at h (fun ν => (hξ ν).meas) hτ.meas x) (X_gauss h x) (X_mean h x) (X_cov h x)
    (F := fun ψ => Gf j χ g μ c ψ * v1 g μ c ((ψ : E3 → ℝ) x))
    (F' := fun ψ => Gf j χ g μ c ψ * (Jf j (KK ξ τ C₀ x) - V1 χ g μ c ψ (KK ξ τ C₀ x)) * v1 g μ c ((ψ : E3 → ℝ) x) +
      Gf j χ g μ c ψ * (v2 g μ c ((ψ : E3 → ℝ) x) * (KK ξ τ C₀ x : E3 → ℝ) x))
    ((Gf_meas hj hχ).mul m1) ((((Gf_meas hj hχ).mul (measurable_const.sub (V1_meas hχ _))).mul m1).add
      ((Gf_meas hj hχ).mul (m2.mul measurable_const))) (fun ψ => ?_) ?_ ?_
  · have h1 := Gf_deriv hj hχ ψ (KK ξ τ C₀ x) (g := g) (μ := μ) (c := c)
    have h2 : HasDerivAt (fun s : ℝ => v1 g μ c (((ψ + s • KK ξ τ C₀ x : Sm) : E3 → ℝ) x))
        (v2 g μ c ((ψ : E3 → ℝ) x) * (KK ξ τ C₀ x : E3 → ℝ) x) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => (ψ : E3 → ℝ) x + s * (KK ξ τ C₀ x : E3 → ℝ) x) ((KK ξ τ C₀ x : E3 → ℝ) x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((KK ξ τ C₀ x : E3 → ℝ) x)).const_add ((ψ : E3 → ℝ) x)
      have h4 : HasDerivAt (v1 g μ c) (v2 g μ c ((ψ : E3 → ℝ) x)) ((ψ : E3 → ℝ) x + 0 * (KK ξ τ C₀ x : E3 → ℝ) x) := by
        rw [zero_mul, add_zero]; exact v1_deriv g μ c _
      exact h4.comp 0 h3
    have h5 := h1.mul h2
    refine h5.congr_deriv ?_
    simp
  · exact ((um_X h hξ hτ).mul (hG.mul (um_v1 h))).integrable x
  · have : UM P fun ω _ => V1 χ g μ c (φ ω) (KK ξ τ C₀ x) := by
      refine ⟨((V1_meas hχ _).comp h.meas).comp measurable_fst, fun p => ?_⟩
      obtain ⟨C, hC⟩ := hV.mom p
      exact ⟨C, fun _ => hC x⟩
    exact (((hG.mul ((UM.const _).sub this)).mul (um_v1 h)).add (hG.mul ((um_v2 h).mul (UM.const _)))).integrable x

end

end Ward1

end ConformalPhi4
