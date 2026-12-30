import ConformalPhi4.WardAffine

/-! §3.1. Extract the single marked coefficient of the canonical complex line. -/

open MeasureTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Ins

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X}

/-- Representatives along the line with the background extraction kept fixed. -/
structure StepLine (M : FluctuationLaw D) (hL : Odd L) (u : StepInput σ hσ)
    (K w : ∀ X, Activity σ hσ X) (y : Blk) where
  P : ∀ l : Blk, DoubleActivity σ hσ {l}
  localP : IsLocalP L e D.cov u.g u.m P
  meas : ∀ l : Blk, l.lev = 0 → ∀ φ, Measurable
    (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ)
  J : ℂ → ∀ X, Activity σ hσ X
  formula : ∀ z, (fun X => (J z X).toFun) = fluctuationFor L hL e D.cov M.P u.g u.m
    (fun X => (perturb K w z X).shift) P
  support : ∀ z, SupportedOnPolymers L 1 (fun X => J z X)
  affine : ∀ z : ℂ, LineAt (up (L := L) y) (1-z) z (J z) (J 0) (J 1)
  regular : ∀ z Z, Regular (extractBackground L e D.cov M.P u (J z) Z)

theorem LocalEstimates.stepLine
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (ho : Odd L)
    (hd : 0 ≤ scalingDimension e) (hg : 0 < gbar) (hh : 0 < activityRadius c gbar)
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => K X) ≠ ⊤)
    (hv : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤)
    (hy : ∀ X, y ∉ X → ∀ φ, w X φ = 0) : Nonempty (StepLine M ho u K w y) := by
  obtain ⟨P,hP,hm,h⟩ := H.regular_step hk ha ho hd hg hh u hc K w hs hw hf hv
  choose J hj using h
  refine ⟨⟨P,hP,hm,J,fun z => (hj z).1,fun z => (hj z).2.1,?_,fun z => (hj z).2.2.1⟩⟩
  have ht (z : ℂ) := supported_finite ho.pos (perturb_supported hs hw z)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv⟩)
      (perturb_le K w L 0 0 (activityRadius c gbar) κ (referenceRadius L e) z).1)
  intro z X x
  have he (a : ℂ) := congrFun (congrFun (hj a).1 X) x
  rw [he,he,he]
  have hl : LineAt y (1-z) z (perturb K w z) (perturb K w 0) (perturb K w 1) := by
    intro W φ
    rw [show perturb K w 0 W φ = K W φ by simp [perturb,Activity.add,Activity.smul]]
    exact perturb_line K w hy z W φ
  exact H.affine_fluctuation ho hk ha hg hc hh hl (by ring) (ht 0) (ht 1) hP x

namespace StepLine
variable (T : StepLine M hL u K w y)

def output (z : ℂ) := extractBackground L e D.cov M.P u (T.J z)
def marked : RemainderData σ hσ := T.output 1 - T.output 0

theorem regular_marked (X) : Regular (T.marked X) := (T.regular 1 X).sub (T.regular 0 X)

theorem supported_marked : SupportedOnPolymers L 1 T.marked := by
  intro X hx φ
  simp only [marked,Pi.sub_apply,output,extractBackground,
    extractionFor_supported _ _ _ _ _ _ _ _ X hx,sub_zero]

theorem off (X) (hx : up (L := L) y ∉ X) (φ : Field σ hσ X) : T.marked X φ = 0 :=
  sub_eq_zero.mpr (((T.affine 1).extraction (by ring) hL.pos e D.cov M.P u X φ).2 hx).1

theorem output_eq (z : ℂ) (X) (φ : Field σ hσ X) :
    T.output z X φ = T.output 0 X φ + z * T.marked X φ := by
  by_cases hx : up (L := L) y ∈ X
  · change _ = _ + z * (T.output 1 X φ - T.output 0 X φ)
    have h : T.output z X φ = (1-z)*T.output 0 X φ + z*T.output 1 X φ :=
      ((T.affine z).extraction (by ring) hL.pos e D.cov M.P u X φ).1 hx
    rw [h]; ring
  · rw [T.off X hx,mul_zero,add_zero]
    exact (((T.affine z).extraction (by ring) hL.pos e D.cov M.P u X φ).2 hx).1

set_option maxHeartbeats 800000 in
theorem jets (d : ℝ) : JetLine L 1 d T.output := by
  have hs (z X) : ContDiff ℝ 9 (T.output z X) := by
    obtain ⟨U,hU⟩ := T.regular z X
    exact (show U.toFun = T.output z X from hU) ▸ U.smooth
  refine ⟨fun X _ => hs 0 X,fun X _ => hs 1 X,fun X _ x j hj v => ?_⟩
  obtain ⟨U,hU⟩ := T.regular_marked X
  have he (z : ℂ) : iteratedFDeriv ℝ j (T.output z X) x v =
      iteratedFDeriv ℝ j (T.output 0 X) x v + z * iteratedFDeriv ℝ j U x v := by
    have h₀ : ContDiff ℝ j (T.output 0 X) := (hs 0 X).of_le (by exact_mod_cast hj)
    have h₁ : ContDiff ℝ j U := U.smooth.of_le (by exact_mod_cast hj)
    rw [funext (T.output_eq z X),← hU]
    change iteratedFDeriv ℝ j (fun t => T.output 0 X t + z • U t) x v = _
    rw [fun_iteratedFDeriv_add_apply h₀.contDiffAt (h₁.const_smul z).contDiffAt,
      iteratedFDeriv_const_smul_apply' (a := z) h₁.contDiffAt,add_apply,smul_apply,smul_eq_mul]
  rw [funext he]
  fun_prop


theorem marked_star (p t : ℝ) {d b : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hb : 0 ≤ b)
    (h : ∀ z ∈ lineDisk d, globalZeroNorm L 1 p t (T.output z) ≤ ENNReal.ofReal b) :
    globalZeroNorm L 1 p t T.marked ≤ ENNReal.ofReal (4*b*d) :=
  ((T.jets d).weighted p 1 0 t ENNReal.one_ne_top).2.trans (probe_bound hd hd' hb h)

theorem marked_field (p h κ : ℝ) {d b : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) (hb : 0 ≤ b)
    (hu : ∀ z ∈ lineDisk d, globalFieldNorm L 1 p h κ (T.output z) ≤ ENNReal.ofReal b) :
    globalFieldNorm L 1 p h κ T.marked ≤ ENNReal.ofReal (4*b*d) := by
  have hv := ((T.jets d).weighted p h κ 1 ENNReal.one_ne_top).1
  simp only [one_mul] at hv
  exact hv.trans (probe_bound hd hd' hb hu)

end StepLine
end
end ConformalPhi4.BMS
