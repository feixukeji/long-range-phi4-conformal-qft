/-
主模型的方差等于 `C_{-∞}` 的二次型。
-/
import ConformalPhi4.ModelLaw
import ConformalPhi4.FourCov2
import ConformalPhi4.GloK

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster FourCov FracGauss

/-- 坐标。 -/
lemma vol_ofLp : MeasurePreserving (fun x : R3 => (WithLp.ofLp x : E3)) volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)

lemma ofLp_smooth : ContDiff ℝ ∞ fun x : R3 => (WithLp.ofLp x : E3) := (EuclideanSpace.equiv (Fin 3) ℝ).contDiff

lemma int_R3 (f : E3 → ℝ) : ∫ x : R3, f (WithLp.ofLp x) = ∫ y : E3, f y :=
  vol_ofLp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding f

lemma lint_R3 (f : E3 → ℝ≥0∞) : ∫⁻ x : R3, f (WithLp.ofLp x) = ∫⁻ y : E3, f y :=
  vol_ofLp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding f

/-- 紧支光滑函数看成 `ℝ³` 上的 Schwartz 函数。 -/
noncomputable def sch (g : Sm) (hg : Cs g) : 𝓢(R3, ℝ) :=
  (show HasCompactSupport fun x : R3 => (g : E3 → ℝ) (WithLp.ofLp x) from hg.comp_homeomorph (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph).toSchwartzMap ((sm g).comp ofLp_smooth)

lemma sch_apply (g : Sm) (hg : Cs g) (x : R3) : sch g hg x = (g : E3 → ℝ) (WithLp.ofLp x) := rfl

/-- `w ↦ ρ(y - w)`。 -/
noncomputable def hsc (ρ : Sm) (hρ : Cs ρ) (y : E3) : 𝓢(R3, ℝ) :=
  (show HasCompactSupport fun x : R3 => (ρ : E3 → ℝ) (y - WithLp.ofLp x) from hρ.comp_homeomorph ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.trans (Homeomorph.subLeft y))).toSchwartzMap
    ((sm ρ).comp (contDiff_const.sub ofLp_smooth))

lemma hsc_apply (ρ : Sm) (hρ : Cs ρ) (y : E3) (x : R3) : hsc ρ hρ y x = (ρ : E3 → ℝ) (y - WithLp.ofLp x) := rfl

namespace CD

variable (D : CD)

/-- 噪声核写成卷积。 -/
lemma kS_cvv (y : E3) {τ : ℝ} (hτ : 0 < τ) (z : R3) : D.kS [] y (τ, WithLp.ofLp z) = τ ^ (-D.Δ - 2) * cvv τ (hsc D.ρ D.ρc y) (sch D.g D.gc) z := by
  rw [kS, if_pos hτ]
  show τ ^ (-D.Δ - 2) * (cvl D.ρ (D.gt τ) : E3 → ℝ) (y - WithLp.ofLp z) = _
  congr 1
  rw [cvl_apply' D.ρc, cvv]
  have h1 := int_R3 fun w => (D.ρ : E3 → ℝ) (y - w) * (D.g : E3 → ℝ) (τ⁻¹ • (w - WithLp.ofLp z))
  refine Eq.trans ?_ h1.symm
  rw [← integral_sub_right_eq_self (fun x => (D.ρ : E3 → ℝ) (y - WithLp.ofLp z - x) * (D.gt τ : E3 → ℝ) x) (WithLp.ofLp z)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show (D.ρ : E3 → ℝ) (y - WithLp.ofLp z - (w - WithLp.ofLp z)) * (1 * (D.g : E3 → ℝ) (τ⁻¹ • (w - WithLp.ofLp z))) = _
  rw [one_mul]; congr 2; abel

/-- 有限线性组合。 -/
noncomputable def hsum (S : Finset E3) (t : S → ℝ) : 𝓢(R3, ℝ) := ∑ q : S, t q • hsc D.ρ D.ρc q

lemma cvv_int (h G : 𝓢(R3, ℝ)) (τ : ℝ) (z : R3) : Integrable fun w => h w * G (τ⁻¹ • (w - z)) := by
  obtain ⟨C, hC, hb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖G x‖ ≤ C := ⟨SchwartzMap.seminorm ℝ 0 0 G, apply_nonneg _ _, fun x => SchwartzMap.norm_le_seminorm ℝ G x⟩
  exact h.integrable.mul_bdd (c := C) ((G.continuous.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun w => hb _)

lemma hsum_apply (S : Finset E3) (t : S → ℝ) (w : R3) : D.hsum S t w = ∑ q : S, t q * hsc D.ρ D.ρc q w := by
  let ev : 𝓢(R3, ℝ) →+ ℝ := { toFun := fun f => f w, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : ev (D.hsum S t) = ∑ q : S, ev (t q • hsc D.ρ D.ρc q) := by rw [hsum, map_sum]
  exact h1

lemma cvv_sum (S : Finset E3) (t : S → ℝ) (G : 𝓢(R3, ℝ)) (τ : ℝ) (z : R3) : cvv τ (D.hsum S t) G z = ∑ q : S, t q * cvv τ (hsc D.ρ D.ρc q) G z := by
  have e : ∀ w, D.hsum S t w * G (τ⁻¹ • (w - z)) = ∑ q : S, t q * (hsc D.ρ D.ρc q w * G (τ⁻¹ • (w - z))) := fun w => by
    rw [hsum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
  have h1 : cvv τ (D.hsum S t) G z = ∫ w, ∑ q : S, t q * (hsc D.ρ D.ρc q w * G (τ⁻¹ • (w - z))) := integral_congr_ae (ae_of_all _ e)
  rw [h1, integral_finset_sum _ fun q _ => (cvv_int _ G τ z).const_mul (t q)]
  exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _

/-- 归一化：`g` 的倍数选得使协方差恰为 `C_{-∞}`。 -/
def Nrm : Prop := kap (3 - 2 * D.Δ) (sch D.g D.gc) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1

lemma sch_rad (hr : Rad (D.g : E3 → ℝ)) (A : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : sch D.g D.gc (A x) = sch D.g D.gc x := by
  rw [sch_apply, sch_apply]
  exact hr _ _ (by rw [eu_ofLp, eu_ofLp, A.norm_map])

lemma d3 : (Module.finrank ℝ R3 : ℝ) = 3 := by simp

lemma covF (Δ : ℝ) (h : 𝓢(R3, ℝ)) : ∫ k : R3, ‖FT R3 h k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-(3 - 2 * Δ)) = covForm Δ h := by
  unfold covForm; rw [d3]; simp only [FT_apply]

lemma kS_sum (S : Finset E3) (t : S → ℝ) {τ : ℝ} (hτ : 0 < τ) (z : R3) :
    (∑ q : S, t q * D.kS [] q (τ, WithLp.ofLp z)) ^ 2 = τ ^ (3 - 2 * D.Δ - 1 - 2 * 3) * cvv τ (D.hsum S t) (sch D.g D.gc) z ^ 2 := by
  have e0 : ∀ q : S, t q * D.kS [] q (τ, WithLp.ofLp z) = τ ^ (-D.Δ - 2) * (t q * cvv τ (hsc D.ρ D.ρc q) (sch D.g D.gc) z) := fun q => by
    rw [D.kS_cvv _ hτ]; ring
  rw [Finset.sum_congr rfl fun q _ => e0 q, ← Finset.mul_sum, ← cvv_sum, mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; congr 1; push_cast; ring

lemma kS_tau (S : Finset E3) (t : S → ℝ) (τ : ℝ) : ∫⁻ z : E3, ENNReal.ofReal ((∑ q : S, t q * D.kS [] q (τ, z)) ^ 2) =
    (Ioi (0 : ℝ)).indicator (fun τ => ENNReal.ofReal (τ ^ (3 - 2 * D.Δ - 1 - 2 * 3)) * ∫⁻ z : R3, ENNReal.ofReal (cvv τ (D.hsum S t) (sch D.g D.gc) z ^ 2)) τ := by
  by_cases hτ : 0 < τ
  · rw [indicator_of_mem (show τ ∈ Ioi (0 : ℝ) from hτ), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lint_R3 fun z => ENNReal.ofReal ((∑ q : S, t q * D.kS [] q (τ, z)) ^ 2)]
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity), D.kS_sum S t hτ]
  · rw [indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ)]
    have : ∀ z : E3, ENNReal.ofReal ((∑ q : S, t q * D.kS [] q (τ, z)) ^ 2) = 0 := fun z => by
      have h0 : ∀ q : S, D.kS [] q (τ, z) = 0 := fun q => if_neg hτ
      simp [h0]
    simp only [this, lintegral_zero]

lemma cov_h (hr : Rad (D.g : E3 → ℝ)) (hn : D.Nrm) (h : 𝓢(R3, ℝ)) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (3 - 2 * D.Δ - 1 - 2 * 3)) * ∫⁻ z : R3, ENNReal.ofReal (cvv τ h (sch D.g D.gc) z ^ 2) = ENNReal.ofReal (covForm D.Δ h) := by
  have h1 := D.hΔ; have h2 := D.hΔ'
  have hs := cov_split (E := R3) (a := 3 - 2 * D.Δ) (by linarith) (by rw [d3]; linarith) h (D.sch_rad hr) (e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)
  have hn' : kap (3 - 2 * D.Δ) (sch D.g D.gc) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1 := hn
  rw [hn', one_mul, covF, d3] at hs
  exact hs

/-- **噪声向量的范数是 `C_{-∞}` 的二次型。** -/
theorem kS_cov (hr : Rad (D.g : E3 → ℝ)) (hn : D.Nrm) (S : Finset E3) (t : S → ℝ) :
    ∫⁻ p : ℝ × E3, ENNReal.ofReal ((∑ q : S, t q * D.kS [] q p) ^ 2) = ENNReal.ofReal (covForm D.Δ (D.hsum S t)) := by
  have hm0 : Measurable fun p : ℝ × E3 => ∑ q : S, t q * D.kS [] q p := Finset.measurable_sum _ fun q _ => (D.kS_meas [] q).const_mul _
  have hm : Measurable fun p : ℝ × E3 => ENNReal.ofReal ((∑ q : S, t q * D.kS [] q p) ^ 2) := (hm0.pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ p : ℝ × E3, ENNReal.ofReal ((∑ q : S, t q * D.kS [] q p) ^ 2) = ∫⁻ τ : ℝ, ∫⁻ z : E3, ENNReal.ofReal ((∑ q : S, t q * D.kS [] q (τ, z)) ^ 2) := by
    rw [Measure.volume_eq_prod]; exact lintegral_prod _ hm.aemeasurable
  rw [h1, ← D.cov_h hr hn, ← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr fun τ => D.kS_tau S t τ

end CD

end FC

end Flow

end ConformalPhi4
