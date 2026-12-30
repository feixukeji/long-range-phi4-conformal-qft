import ConformalQFT.BridgePeriod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Two applications of the scalar mean value theorem control the
mixed quotient even when the two increments have unrelated sizes. -/
namespace ConformalQFT.Lattice.Bridge
open Filter Topology Set ConformalPhi4 Flow Flow.FC Classical
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

variable {F : E3 → ℝ}

def first (F : E3 → ℝ) (v x : E3) := fderiv ℝ F x v

lemma first_smooth (h : ContDiff ℝ ∞ F) (v : E3) : ContDiff ℝ ∞ (first F v) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma scalar_increment (h : ContDiff ℝ ∞ F) (x v : E3) {t : ℝ} (ht : t ≠ 0) :
    ∃ u : E3, ‖u-x‖ ≤ |t| * ‖v‖ ∧ t⁻¹ * (F (x+t • v) - F x) = first F v u := by
  let g := fun a : ℝ => F (x + a • (t • v))
  have hd (a : ℝ) : HasDerivAt g (t * first F v (x + a • (t • v))) a := by
    have hl : HasDerivAt (fun b : ℝ => x + b • (t • v)) (t • v) a := by
      simpa only [one_smul] using ((hasDerivAt_id' a).smul_const (t • v)).const_add x
    simpa only [Function.comp_def,map_smul,smul_eq_mul,first,g] using
      (((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt a hl)
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
    (fun a _ => (hd a).continuousAt.continuousWithinAt) (fun a _ => hd a)
  refine ⟨x + a • (t • v),?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ha.1]
    exact mul_le_of_le_one_left (by positivity) ha.2.le
  simp only [g,one_smul,zero_smul,add_zero,sub_zero,div_one] at he
  rw [← he,inv_mul_cancel_left₀ ht]

def mixed (F : E3 → ℝ) (v : E3) (t s : ℝ) :=
  s⁻¹ * (t⁻¹ * ((F (t • v - s • v) - F (t • v)) - (F (0 - s • v) - F 0)))

lemma mixed_value (h : ContDiff ℝ ∞ F) (v : E3) {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) :
    ∃ w : E3, ‖w‖ ≤ (|s|+|t|)*‖v‖ ∧ mixed F v t s = first (first F v) (-v) w := by
  let G := fun x : E3 => F (x - s • v) - F x
  have hG : ContDiff ℝ ∞ G := (h.comp (contDiff_id.sub contDiff_const)).sub h
  obtain ⟨u,hu,he⟩ := scalar_increment hG 0 v ht
  obtain ⟨w,hw,hf⟩ := scalar_increment (first_smooth h v) u (-v) hs
  have hp : first G v u = first F v (u - s • v) - first F v u := by
    have h₁ := (hasFDerivAt_comp_sub (s • v)).mpr
      ((h.differentiable (by simp)) (u - s • v)).hasFDerivAt
    exact congrArg (fun A : E3 →L[ℝ] ℝ => A v)
      (h₁.sub ((h.differentiable (by simp)) u).hasFDerivAt).fderiv
  rw [sub_zero] at hu
  rw [norm_neg] at hw
  refine ⟨w,?_,?_⟩
  · rw [add_mul]
    exact (norm_le_norm_sub_add w u).trans (add_le_add hw hu)
  rw [zero_add,hp] at he
  rw [smul_neg,← sub_eq_add_neg] at hf
  exact (congrArg (s⁻¹ * ·) he).trans hf

lemma mixed_limit (h : ContDiff ℝ ∞ F) (v : E3) :
    Tendsto (fun p : ℝ × ℝ => mixed F v p.1 p.2)
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (first (first F v) (-v) 0)) := by
  let l := 𝓝[≠] (0:ℝ)
  have h₁ : Tendsto Prod.fst (l ×ˢ l) (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have h₂ : Tendsto Prod.snd (l ×ˢ l) (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hb := (h₂.abs.add h₁.abs).mul_const ‖v‖
  rw [abs_zero,add_zero,zero_mul] at hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (first_smooth (first_smooth h v) (-v)).continuous.continuousAt ε hε
  have hn : ∀ᶠ t in l, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hb.eventually_lt_const hδ,tendsto_fst.eventually hn,
    tendsto_snd.eventually hn] with p hp ht hs
  obtain ⟨w,hw,he⟩ := mixed_value h v ht hs
  rw [he]
  exact hd (by rw [dist_zero_right]; exact hw.trans_lt hp)

end
end ConformalQFT.Lattice.Bridge
