import ConformalPhi4.WardRealExtraction

/-! The free step preserves real-valued activities
after relabeling. -/
open MeasureTheory Finset Filter
open scoped ComplexConjugate ENNReal Pointwise
namespace ConformalPhi4.BMS.Reality
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {g m : ℂ} {u : StepInput σ hσ}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
variable (hr : RealInput L 0 u) (hs : SupportedOnPolymers L 0 u.R)

lemma real_rep {α : Type*} {f : α → ℂ} (hf : ∀ x, conj (f x) = f x) :
    f = fun x => ((f x).re : ℂ) := funext fun x => (Complex.conj_eq_iff_re.mp (hf x)).symm

lemma real_rep₂ {α β : Type*} {f : α → β → ℂ} (hf : ∀ x y, conj (f x y) = f x y) :
    f = fun x y => ((f x y).re : ℂ) := funext fun x => real_rep (hf x)

theorem real_finite (L : ℕ) (μ : Measure Sm) (A : Finset Blk) (v : Blk → ℂ)
    (K : Finset Blk → Sm → ℂ) (p : Blk → Sm → ℂ) (F : Finset Blk → Blk → ℂ)
    (E : Blk → ℂ) (Z : Finset Blk)
    (hv : ∀ x, conj (v x) = v x) (hK : ∀ X ζ, conj (K X ζ) = K X ζ)
    (hp : ∀ x ζ, conj (p x ζ) = p x ζ) (hF : ∀ W l, conj (F W l) = F W l)
    (hE : ∀ x, conj (E x) = E x) :
    conj (finiteStep L μ A v K p F E Z) = finiteStep L μ A v K p F E Z := by
  rw [real_rep hv,real_rep₂ hK,real_rep₂ hp,real_rep₂ hF,real_rep hE,
    finiteStep_ofReal,Complex.conj_ofReal]

variable {ho : Odd L} {y : Blk} {K w : ∀ X, Activity σ hσ X}
  (T : StepLine M ho u K w y)
  (hK : (fun X => (K X).toFun) = stepInputK L 0 (D.C : E3 → ℝ) u)
  (hw : SupportedOnPolymers L 0 (fun X => w X))
  (hv : RealData (fun X => w X))

include hr hs T hK hw hv in
theorem output (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) {a : ℂ} (ha : conj a = a) :
    conj (T.output a Z φ) = T.output a Z φ := by
  have hb : SupportedOnPolymers L 0 (fun X => K X) := by rw [hK]; exact stepInputK_supported _ hs
  have hB : RealData (fun X => K X) := by rw [hK]; exact stepInput_real hr hs _
  have hg := Complex.conj_eq_iff_im.mpr hr.1
  have hm := Complex.conj_eq_iff_im.mpr hr.2.1
  have hf := frozen hr hs e D.cov M.P
  rw [T.finite_output hb hw a hz φ]
  apply real_finite
  · intro x
    unfold fineWeight
    split <;> simp only [← Complex.exp_conj,map_neg,potential_real hg hm,map_one]
  · intro Y ζ
    unfold fineActivity
    split_ifs
    · simp only [perturb,Activity.add,Activity.smul,smul_eq_mul,map_add,map_mul,ha]
      rw [hB,hv]
    · exact map_zero _
  · intro x ζ
    unfold fineDifference
    split <;> simp only [localP,map_sub,← Complex.exp_conj,map_neg,potential_real hg hm,map_zero]
  · intro W l
    split_ifs
    · rw [map_add,(hf W l).1,(hf W l).2]
    · exact map_zero _
  · intro l
    rw [map_sum]
    exact sum_congr rfl fun W _ => (hf W l).1

include hr hs T hK hw hv in
theorem marked : RealData T.marked := by
  intro Z φ
  by_cases hx : IsPoly L 1 Z
  · simp only [StepLine.marked,Pi.sub_apply,map_sub,
      output hr hs T hK hw hv hx φ (map_one _),output hr hs T hK hw hv hx φ (map_zero _)]
  rw [T.supported_marked Z hx φ,map_zero]

theorem RealData.relabel {f : RemainderData σ hσ} (hf : RealData f) :
    RealData (relabelRemainder L 0 1 f) := by
  intro X φ
  unfold relabelRemainder
  split_ifs
  · exact hf _ _
  · exact map_zero _

end
end ConformalPhi4.BMS.Reality
