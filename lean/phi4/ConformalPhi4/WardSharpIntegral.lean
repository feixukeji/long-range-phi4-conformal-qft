import ConformalPhi4.WardIntegral
import ConformalPhi4.BMSTraceBound

/-! §3.1. Integration preserves continuity in the stronger norm on multilinear forms. -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {j : ℕ} {p : Seminorm ℝ E}

lemma sharp_eval_le (D : E [×j]→L[ℝ] ℂ) (v : Fin j → E) (hv : ∀ i, p (v i) ≤ 1) :
    ENNReal.ofReal ‖D v‖ ≤ sharp p D :=
  le_iSup (fun u : Fin j → {x : E // p x ≤ 1} => ENNReal.ofReal ‖D fun i => (u i).val‖)
    (fun i => ⟨v i, hv i⟩)

theorem opNorm_of_sharp {C b : ℝ} (hC : 0 < C) (hp : ∀ u, p u ≤ C * ‖u‖)
    (hb : 0 ≤ b) {D : E [×j]→L[ℝ] ℂ} (hd : sharp p D ≤ ENNReal.ofReal b) :
    ‖D‖ ≤ C^j * b := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := hz
    rw [D.map_coord_zero i hi, norm_zero]; positivity
  push Not at hz
  let r := fun i => C * ‖v i‖
  have hr (i) : 0 < r i := mul_pos hC (norm_pos_iff.mpr (hz i))
  let u := fun i => (r i)⁻¹ • v i
  have hu (i) : p (u i) ≤ 1 := by
    dsimp only [u]
    rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr (hr i).le),
      inv_mul_le_iff₀ (hr i), mul_one]
    exact hp _
  have h := (ENNReal.ofReal_le_ofReal_iff hb).mp ((sharp_eval_le D u hu).trans hd)
  have he : v = fun i => r i • u i := by
    funext i; exact (smul_inv_smul₀ (hr i).ne' (v i)).symm
  conv_lhs => rw [he, ContinuousMultilinearMap.map_smul_univ, norm_smul,
    Real.norm_of_nonneg (prod_nonneg (fun i _ => (hr i).le))]
  refine (mul_le_mul_of_nonneg_left h (prod_nonneg fun i _ => (hr i).le)).trans_eq ?_
  simp only [r, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,mul_right_comm]

lemma sharp_meas {D : α → E [×j]→L[ℝ] ℂ} (hd : AEStronglyMeasurable D μ) :
    AEStronglyMeasurable (fun a => (sharp p (D a)).toReal) μ := by
  let : MeasurableSpace (E [×j]→L[ℝ] ℂ) := borel _
  let : BorelSpace (E [×j]→L[ℝ] ℂ) := ⟨rfl⟩
  have hs : LowerSemicontinuous (fun A : E [×j]→L[ℝ] ℂ => sharp p A) := by
    unfold sharp
    apply lowerSemicontinuous_iSup
    intro v
    exact (ENNReal.continuous_ofReal.comp (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin j => E) ℂ (fun i => (v i).val)).continuous.norm).lowerSemicontinuous
  exact (hs.measurable.ennreal_toReal.comp_aemeasurable hd.aemeasurable).aestronglyMeasurable

theorem sharp_integral_le {D : α → E [×j]→L[ℝ] ℂ} {b : α → ℝ}
    (hd : Integrable D μ) (hb : Integrable b μ) (hb₀ : ∀ a, 0 ≤ b a)
    (h : ∀ a, sharp p (D a) ≤ ENNReal.ofReal (b a)) :
    sharp p (∫ a, D a ∂μ) ≤ ENNReal.ofReal (∫ a, b a ∂μ) := by
  refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
  rw [ContinuousMultilinearMap.integral_apply hd]
  exact norm_integral_le_of_norm_le hb (Eventually.of_forall fun a =>
    (ENNReal.ofReal_le_ofReal_iff (hb₀ a)).mp
      ((sharp_eval_le _ _ fun i => (v i).property).trans (h a)))

theorem tendsto_sharp_integral {D : E → α → E [×j]→L[ℝ] ℂ} {x : E}
    (hd : ∀ y, Integrable (D y) μ)
    (hc : ∀ a, Tendsto (fun y => sharp p (D y a - D x a)) (𝓝 x) (𝓝 0))
    {b : α → ℝ} (hb : Integrable b μ) (hb₀ : ∀ a, 0 ≤ b a)
    (h : ∀ᶠ y in 𝓝 x, ∀ a, sharp p (D y a) ≤ ENNReal.ofReal (b a)) :
    Tendsto (fun y => sharp p ((∫ a, D y a ∂μ) - ∫ a, D x a ∂μ)) (𝓝 x) (𝓝 0) := by
  let d := fun y a => (sharp p (D y a - D x a)).toReal
  have hme (y) : AEStronglyMeasurable (d y) μ :=
    sharp_meas ((hd y).sub (hd x)).aestronglyMeasurable
  have hle : ∀ᶠ y in 𝓝 x, ∀ a,
      sharp p (D y a - D x a) ≤ ENNReal.ofReal (b a + b a) := by
    filter_upwards [h] with y hy a
    refine iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    rw [sub_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (ENNReal.ofReal_le_ofReal_iff (hb₀ a)).mp
        ((sharp_eval_le _ _ fun i => (v i).property).trans (hy a))
    · exact (ENNReal.ofReal_le_ofReal_iff (hb₀ a)).mp
        ((sharp_eval_le _ _ fun i => (v i).property).trans (h.self_of_nhds a))
  have hbd : ∀ᶠ y in 𝓝 x, ∀ᵐ a ∂μ, ‖d y a‖ ≤ b a + b a := by
    filter_upwards [hle] with y hy
    exact Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (show 0 ≤ d y a from ENNReal.toReal_nonneg)]
      exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (hb₀ a) (hb₀ a)) (hy a)
  have ht := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ))
    _ (Eventually.of_forall hme) hbd (hb.add hb) (Eventually.of_forall fun a => by
      simpa only [d,Function.comp_def,ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hc a))
  rw [integral_zero] at ht
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hbd,hle] with y hy hy'
  rw [← integral_sub (hd y) (hd x)]
  refine sharp_integral_le ((hd y).sub (hd x)) ((hb.add hb).mono' (hme y) hy)
    (fun _ => ENNReal.toReal_nonneg) (fun a => ?_)
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hy' a))).symm.le

variable {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
local notation "V" => Field σ hσ X
local notation "q" => directionNorm σ hσ X

/-- Local, order-by-order domination in the C² direction norm. -/
structure SharpDom (μ : Measure α) (K : α → Activity σ hσ X) : Prop where
  meas : ∀ j ≤ 9, ∀ x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ j (K a) x) μ
  bound : ∀ j ≤ 9, ∀ x : V, ∃ s ∈ 𝓝 x, ∃ b : α → ℝ, Integrable b μ ∧
    (∀ a, 0 ≤ b a) ∧ ∀ a, ∀ y ∈ s, sharp q (iteratedFDeriv ℝ j (K a) y) ≤ ENNReal.ofReal (b a)

namespace SharpDom
variable {K : α → Activity σ hσ X} (H : SharpDom μ K) (B : TraceBound σ hσ X)
include H B

theorem dominated : DominatedJets μ (fun a => (K a).toFun) 9 := by
  obtain ⟨C,hC,hp⟩ := B
  refine ⟨fun a => (K a).smooth, H.meas, fun j hj x => ?_⟩
  obtain ⟨s,hs,b,hb,hb₀,h⟩ := H.bound j hj x
  refine ⟨s,hs,_,hb.const_mul ((C+1)^j),fun a y hy => ?_⟩
  exact opNorm_of_sharp (by positivity : 0 < C+1)
    (fun u => (hp u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (hb₀ a) (h a y hy)

/-- All three activity axioms, including the top-order strong direction continuity. -/
def average : Activity σ hσ X where
  toFun x := ∫ a, K a x ∂μ
  smooth := (H.dominated B).contDiff
  finiteSharp j hj x := by
    obtain ⟨s,hs,b,hb,hb₀,h⟩ := H.bound j hj x
    rw [(H.dominated B).interchange hj]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (sharp_integral_le ((H.dominated B).integrable hj x) hb hb₀
        (fun a => h a x (mem_of_mem_nhds hs)))
  continuousSharp j hj x := by
    obtain ⟨s,hs,b,hb,hb₀,h⟩ := H.bound j hj x
    simp only [(H.dominated B).interchange hj]
    exact tendsto_sharp_integral (fun y => (H.dominated B).integrable hj y)
      (fun a => (K a).continuousSharp j hj x) hb hb₀
      (eventually_of_mem hs fun y hy a => h a y hy)

end SharpDom
end
end ConformalPhi4.BMS
