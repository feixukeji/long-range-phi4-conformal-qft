import ConformalPhi4.BMSActivity
import Mathlib.MeasureTheory.Function.Holder

/-! 把有限测度上的有界被积函数放入 L∞，连续双线性乘法和 L¹ 配对给出 Fréchet 光滑性。 -/
open MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace α]

def SmoothBounded (μ : Measure α) (f : E → α → ℂ) : Prop :=
  ∃ F : E → Lp ℂ ∞ μ, ContDiff ℝ 9 F ∧ ∀ x, (F x : α → ℂ) =ᵐ[μ] f x

namespace SmoothBounded
variable {μ : Measure α} {f g : E → α → ℂ}

theorem congr (h : SmoothBounded μ f) (he : ∀ x, f x =ᵐ[μ] g x) :
    SmoothBounded μ g := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨F,hF,fun x => (hf x).trans (he x)⟩

theorem const_fun {u : α → ℂ} (hu : MemLp u ∞ μ) : SmoothBounded μ (fun _ : E => u) :=
  ⟨fun _ => hu.toLp u, contDiff_const, fun _ => hu.coeFn_toLp⟩

theorem const (c : ℂ) : SmoothBounded μ (fun (_ : E) (_ : α) => c) :=
  const_fun (memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (Filter.Eventually.of_forall fun _ => le_rfl))

theorem add (hf : SmoothBounded μ f) (hg : SmoothBounded μ g) :
    SmoothBounded μ (fun v x => f v x + g v x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨fun v => F v + G v,hF.add hG,fun x => (Lp.coeFn_add _ _).trans ((hf x).add (hg x))⟩

theorem sub (hf : SmoothBounded μ f) (hg : SmoothBounded μ g) :
    SmoothBounded μ (fun v x => f v x - g v x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨fun v => F v - G v,hF.sub hG,fun x => (Lp.coeFn_sub _ _).trans ((hf x).sub (hg x))⟩

theorem mul (hf : SmoothBounded μ f) (hg : SmoothBounded μ g) :
    SmoothBounded μ (fun v x => f v x * g v x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := B.holderL μ ∞ ∞ ∞
  exact ⟨fun x => T (F x) (G x), (T.contDiff.comp hF).clm_apply hG,
    fun x => (B.coeFn_holder (r := ∞) (F x) (G x)).trans ((hf x).mul (hg x))⟩

theorem pow (hf : SmoothBounded μ f) (n : ℕ) : SmoothBounded μ (fun v x => f v x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (S : Finset ι) {u : ι → E → α → ℂ} (hu : ∀ i ∈ S, SmoothBounded μ (u i)) :
    SmoothBounded μ (fun v x => ∑ i ∈ S, u i v x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu _ (Finset.mem_insert_self _ _)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem weighted (h : SmoothBounded μ f) {w : α → ℂ} (hw : Integrable w μ) :
    ContDiff ℝ 9 fun v => ∫ x, w x * f v x ∂μ := by
  obtain ⟨F,hF,hf⟩ := h
  let W := hw.toL1 w
  let B := ContinuousLinearMap.mul ℝ ℂ
  let T := B.lpPairing μ 1 ∞ W
  have he : (fun v => ∫ x, w x * f v x ∂μ) = T ∘ F := by
    funext v
    rw [Function.comp_apply,show T = B.lpPairing μ 1 ∞ W from rfl,B.lpPairing_eq_integral]
    exact integral_congr_ae ((hw.coeFn_toL1.symm).mul (hf v).symm)
  rw [he]
  exact T.contDiff.comp hF

theorem integral [IsFiniteMeasure μ] (h : SmoothBounded μ f) :
    ContDiff ℝ 9 fun v => ∫ x, f v x ∂μ := by
  simpa only [one_mul] using h.weighted (integrable_const (1:ℂ))

theorem linear [IsFiniteMeasure μ] {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ v, AEStronglyMeasurable (f v) μ)
    (ha : ∀ u v, f (u+v) =ᵐ[μ] f u + f v)
    (hs : ∀ (c : ℝ) v, f (c • v) =ᵐ[μ] c • f v)
    (hb : ∀ v, ∀ᵐ x ∂μ, ‖f v x‖ ≤ C * ‖v‖) : SmoothBounded μ f := by
  have hl (v : E) := memLp_top_of_bound (hm v) _ (hb v)
  let F : E →ₗ[ℝ] Lp ℂ ∞ μ :=
    { toFun v := (hl v).toLp (f v)
      map_add' u v := by
        apply Lp.ext
        exact ((hl _).coeFn_toLp.trans (ha _ _)).trans
          ((((hl u).coeFn_toLp.add (hl v).coeFn_toLp).symm).trans (Lp.coeFn_add _ _).symm)
      map_smul' c v := by
        apply Lp.ext
        exact ((hl _).coeFn_toLp.trans (hs _ _)).trans
          ((((hl v).coeFn_toLp.const_smul c).symm).trans (Lp.coeFn_smul _ _).symm) }
  have hF (v) : ‖F v‖ ≤ C * ‖v‖ := by
    have hh : ∀ᵐ x ∂μ, ‖F v x‖ ≤ C * ‖v‖ := by
      filter_upwards [(hl v).coeFn_toLp, hb v] with x hx hh
      exact (congrArg norm hx).trans_le hh
    simpa using Lp.norm_le_of_ae_bound (mul_nonneg hc (norm_nonneg _)) hh
  exact ⟨F,(F.mkContinuous C hF).contDiff,fun v => (hl v).coeFn_toLp⟩

end SmoothBounded
end
end ConformalPhi4.BMS
