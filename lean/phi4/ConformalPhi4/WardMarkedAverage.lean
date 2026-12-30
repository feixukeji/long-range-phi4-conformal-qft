import ConformalPhi4.WardDisjointProduct
import ConformalPhi4.WardWeightedActivity

/-! §3.1. Common shifts of a product, with arbitrarily many difference factors P.
Integrability is kept through the induction so that each subtraction is justified. -/

open MeasureTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling Flow Flow.FC Classical

variable {σ : ℕ} {hσ : 2 ≤ σ} {Y : Finset Blk} {h κ : ℝ}
  {r : Sm → ℝ} {μ : Measure Sm}
local notation "V" => Field σ hσ Y
local notation "R" => restrictSmooth σ hσ Y

theorem SharpDom.integrable {K : Sm → Activity σ hσ Y} (hd : SharpDom μ K)
    (x : V) : Integrable (fun ζ => K ζ x) μ := by
  obtain ⟨s,hs,b,hb,hb₀,h⟩ := hd.bound 0 (by decide) x
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => (V : Type)) ℂ Fin.elim0
  have hm := T.continuous.comp_aestronglyMeasurable (hd.meas 0 (by decide) x)
  refine hb.mono' hm (Eventually.of_forall fun ζ => ?_)
  exact (ENNReal.ofReal_le_ofReal_iff (hb₀ ζ)).mp ((sharp_eval_le _ Fin.elim0
    (fun i => Fin.elim0 i)).trans (h ζ x (mem_of_mem_nhds hs)))

def RegularIntegral (μ : Measure Sm) (F : V → Sm → ℂ) :=
  (∀ x, Integrable (F x) μ) ∧ Regular (fun x => ∫ ζ, F x ζ ∂μ)

lemma RegularIntegral.sub {F G : V → Sm → ℂ} (hf : RegularIntegral μ F) (hg : RegularIntegral μ G) :
    RegularIntegral μ (fun x ζ => F x ζ - G x ζ) := by
  refine ⟨fun x => (hf.1 x).sub (hg.1 x),?_⟩
  simp_rw [integral_sub (hf.1 _) (hg.1 _)]
  exact hf.2.sub hg.2

lemma RegularIntegral.mul_const {F : V → Sm → ℂ} {g : V → ℂ} (hf : RegularIntegral μ F)
    (hg : Regular g) : RegularIntegral μ (fun x ζ => F x ζ * g x) := by
  refine ⟨fun x => (hf.1 x).mul_const _,?_⟩
  simp_rw [integral_mul_const]
  exact hf.2.mul hg

theorem shifted_product {ι : Type*} (ht : TraceBound σ hσ Y)
    (hk : 0 ≤ κ) (hh : 0 < h) (hm : Measurable r)
    (hr : Integrable (fun ζ => |r ζ| * largeReg (2*κ) (R ζ)) μ)
    (s : Finset ι) {b c : ι → V → ℂ} (hb : ∀ i ∈ s, Regular (b i))
    (hc : ∀ i ∈ s, Regular (c i)) (hd : ∀ i ∈ s, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ x, fieldJet h (b i) x ≤ M) {f : V → ℂ}
    (hf : Regular f) (hF : fieldNorm h κ f ≠ ⊤) :
    RegularIntegral μ (fun x ζ => (r ζ : ℂ) * f (R ζ + x) *
      ∏ i ∈ s, (b i (R ζ + x) - c i x)) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨K,rfl⟩ := hf
    have h₁ := K.weightedShift_dom hk hh ENNReal.toReal_nonneg
      (ENNReal.ofReal_toReal hF).symm.le hm hr
    have he (x : V) (ζ : Sm) : (r ζ : ℂ) * K (R ζ + x) = K.weightedShift r ζ x :=
      Complex.real_smul.symm
    simp only [prod_empty,mul_one,he]
    exact ⟨h₁.integrable,⟨h₁.average ht,rfl⟩⟩
  | @insert i s hi ih =>
    have hb' := hb i (mem_insert_self ..)
    have hc' := hc i (mem_insert_self ..)
    obtain ⟨M,hM,hbM⟩ := hd i (mem_insert_self ..)
    have hstep := fun {g} (hg : Regular g) (hG : fieldNorm h κ g ≠ ⊤) =>
      ih (fun j hj => hb j (mem_insert_of_mem hj)) (fun j hj => hc j (mem_insert_of_mem hj))
        (fun j hj => hd j (mem_insert_of_mem hj)) hg hG
    have h' := hstep (hf.mul hb') (ne_top_of_le_ne_top (ENNReal.mul_ne_top hF hM)
      (fieldNorm_mul_bounded hf hb' hh.le κ hbM))
    have hu := h'.sub ((hstep hf hF).mul_const hc')
    convert hu using 1
    funext x ζ
    rw [prod_insert hi]; ring

end
end ConformalPhi4.BMS
