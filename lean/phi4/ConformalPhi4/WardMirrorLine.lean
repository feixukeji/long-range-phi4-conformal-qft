import ConformalPhi4.WardMirrorExtract
import ConformalPhi4.WardMirrorStep
import ConformalPhi4.WardDoubleOperator

/-! Reflection symmetry of a marked coefficient after extraction and relabeling. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}

theorem Symmetric.with_eq {F : RemainderData σ hσ} (h : Symmetric i F)
    (he : Y = mirror i X) (φ : Field σ hσ X) (ψ : Field σ hσ Y) (hr : Rel i φ ψ) :
    F Y ψ = F X φ := by
  subst Y; exact h X φ ψ hr

theorem Symmetric.relabel {F : RemainderData σ hσ} (h : Symmetric i F) :
    Symmetric i (relabelRemainder L 0 1 F) := by
  intro X φ ψ hr
  by_cases hx : IsPoly L 0 X
  swap
  · simp only [relabelRemainder,dif_neg hx,dif_neg (mt (poly i).mp hx)]
  have hy := (poly i).mpr hx
  rw [relabelRemainder,relabelRemainder,dif_pos hy,dif_pos hx]
  refine h.with_eq (by simp only [mirror,image_image]; rfl) _ _ ?_
  intro x y he a
  let f := (layerBlockEquiv hx.2 1).symm x
  let g := (layerBlockEquiv hy.2 1).symm y
  have hg : g.val = reflectBlock i f.val := by
    change blockAtLayer 0 y.val = reflectBlock i (blockAtLayer 0 x.val)
    rw [he]; rfl
  exact hr f g hg a

def reflection (σ : ℕ) (hσ : 2 ≤ σ) (L : ℕ) (h t κ : ℝ) (y : Blk) :
    Submodule ℝ (anchoredSpace σ hσ L h t κ y) where
  carrier := {v | ∀ i, Symmetric i v.val}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := fun {_v _w} hv hw i X φ ψ hr =>
    congrArg₂ (· + ·) (hv i X φ ψ hr) (hw i X φ ψ hr)
  smul_mem' := fun c _ hv i X φ ψ hr => congrArg (c • ·) (hv i X φ ψ hr)

variable {K₁ K₀ Kv CL A A' κ κ' c γ G e gbar p δ η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {ho : Odd L} {K w : ∀ X, Activity σ hσ X} {y : Blk} (T : StepLine M ho u K w y)

theorem bare_fluct (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.bare Z φ = fluctStep L M.P (kids L (nb Z)) (fineWeight ho e D.cov u.g u.m φ)
      (fineActivity ho e w φ) (fun _ _ => 0) Z := by
  rw [StepLine.bare,StepLine.stretch,fluctuationFor]
  simp only [if_pos hz]
  refine congrArg₂ (fun f p => fluctStep L M.P (kids L (nb Z))
    (fineWeight ho e D.cov u.g u.m φ) f p Z) ?_ ?_
  · funext X ζ
    simp only [fineActivity,paint,Activity.shift,Activity.add,Activity.smul,zero_smul,one_smul,zero_add]
  · funext x ζ
    simp only [StepLine.stretchP,Activity.smul,zero_smul,dite_eq_ite,ite_self]

theorem bare (hw : Symmetric i (fun X => w X)) : Symmetric i T.bare := by
  intro Z φ ψ h
  by_cases hz : IsPoly L 1 Z
  swap
  · simp only [StepLine.bare,StepLine.stretch,fluctuationFor,if_neg hz,if_neg (mt (poly i).mp hz)]
  rw [bare_fluct T ((poly i).mpr hz),bare_fluct T hz,nb_map,kids_map ho]
  exact mirror_fluct ho i _ (h.fine_weight ho _ _ _ _) (h.fine_activity ho _ hw) (fun _ _ => rfl) _

theorem perturb_sym (hK : Symmetric i (fun X => K X)) (hw : Symmetric i (fun X => w X)) (z : ℂ) :
    Symmetric i (fun X => perturb K w z X) := by
  intro X φ ψ hr
  change K (mirror i X) ψ + z*w (mirror i X) ψ = K X φ + z*w X φ
  exact congrArg₂ (· + ·) (hK _ _ _ hr) (congrArg (z * ·) (hw _ _ _ hr))

theorem output (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hu : InStepRange L A A' κ c e gbar δ η u)
    (hK : (fun X => (K X).toFun) = stepInputK L 0 (D.C:E3 → ℝ) u)
    (hs : SupportedOnPolymers L 0 (fun X => w X))
    (hw : Symmetric i (fun X => w X)) (z : ℂ) : Symmetric i (T.output z) := by
  intro Z φ ψ h
  by_cases hz : IsPoly L 1 Z
  swap
  · simp only [StepLine.output,extractBackground,extractionFor,if_neg hz,if_neg (mt (poly i).mp hz)]
  have hk : SupportedOnPolymers L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ hu.support
  have hK' : Symmetric i (fun X => K X) := by
    rw [hK]; exact input i u hu.support hu.symmetry D
  have hm (X) (hx : IsPoly L 0 X) := jet_rule H ho.pos hu i hx
  have hf (W l) : stepF₀ L e D.cov M.P u (mirror i W) (reflectBlock i l) =
      stepF₀ L e D.cov M.P u W l := F₀_eq ho i hm D _ _ W l
  rw [T.finite_output hk hs z ((poly i).mpr hz),T.finite_output hk hs z hz,nb_map]
  refine mirror_finite ho i _ (h.fine_weight ho _ _ _ _)
    (h.fine_activity ho e (perturb_sym hK' hw z)) (h.fine_difference ho _ _ _ _) ?_ ?_ _
  · intro W l
    by_cases hl : l ∈ Z
    · have hl' := (mem i l Z).mpr hl
      simp only [dif_pos hl,dif_pos hl',hf]
      exact congrArg (_ + ·) (F₁_eq ho i hm D
        (h.restrict (singleton_subset_iff.mpr hl) (singleton_subset_iff.mpr hl')) _ _ W)
    · simp only [dif_neg hl,dif_neg (mt (mem i l Z).mp hl)]
  · intro l
    rw [← sm_reflect ho.pos,sum_image (injX i).injOn]
    exact sum_congr rfl fun W _ => hf W l

theorem marked (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hu : InStepRange L A A' κ c e gbar δ η u)
    (hK : (fun X => (K X).toFun) = stepInputK L 0 (D.C:E3 → ℝ) u)
    (hs : SupportedOnPolymers L 0 (fun X => w X))
    (hw : Symmetric i (fun X => w X)) : Symmetric i T.marked := by
  intro Z φ ψ h
  exact congrArg₂ (· - ·) (output T H hu hK hs hw 1 Z φ ψ h) (output T H hu hK hs hw 0 Z φ ψ h)

end
end ConformalPhi4.BMS.Mirror
