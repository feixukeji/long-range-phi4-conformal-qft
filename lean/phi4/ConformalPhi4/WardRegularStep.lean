import ConformalPhi4.TheoremDInput
import ConformalPhi4.WardFluctuation

/-! §3.1. Regularity through both stages on the actual line K + z w.
The extraction data throughout the line are those of the unmarked background. -/
open MeasureTheory Filter Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L}
  {K₁ K₀ Kv CL A κ κ' c γ G e gbar p cL es er η : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

theorem perturb_supported {K w : ∀ X, Activity σ hσ X}
    (hs : SupportedOnPolymers L 0 (fun X => K X)) (hw : SupportedOnPolymers L 0 (fun X => w X))
    (z : ℂ) : SupportedOnPolymers L 0 (fun X => perturb K w z X) := by
  intro X hx φ
  change K X φ + z • w X φ = 0
  have hk : K X φ = 0 := hs X hx _
  have hv : w X φ = 0 := hw X hx _
  rw [hk,hv,smul_zero,add_zero]

def extractBackground (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm)
    (u : StepInput σ hσ) (S : ∀ X, Activity σ hσ X) :=
  extractionFor L e D u.g u.m S (stepF₀ L e D μ u) (stepF₁ L e D μ u)

namespace LocalEstimates
variable (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
  (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ')
include H hk ha

theorem background_regular (ho : Odd L) (u : StepInput σ hσ) (S : ∀ X, Activity σ hσ X)
    (Z : Finset Blk) : Regular (extractBackground L e D.cov M.P u S Z) := by
  have ht (l : Blk) : TraceBound σ hσ {l} := H.traceBound hk (i := l.lev) (by simp) ha
  exact extractionFor_regular _ _ _ _ _ _ (fun l _ => ht l)
    (fun W l _ => (ht l).extract_regular D ho _ _ _)

theorem background_bound
    (S : StepEstimates K₁ K₀ CL A κ κ' c cL es er σ L hσ hL e gbar p η D M)
    {u : StepInput σ hσ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6)
    (hu : InStepRange L A A κ c e gbar δ η u)
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (J : ∀ X, Activity σ hσ X) (hs : SupportedOnPolymers L 1 (fun X => J X)) :
    let h := activityRadius c gbar
    let t := referenceRadius L e
    let a := globalFieldNorm L 1 (p+4) h κ (fun X => J X)
    let b := globalZeroNorm L 1 (p+4) t (fun X => J X)
    let E := extractBackground L e D.cov M.P u J
    (a ≤ ENNReal.ofReal es → globalFieldNorm L 1 p h κ E ≤
        ENNReal.ofReal K₀ * (a + ENNReal.ofReal (CL / (cL*gbar⁻¹)))) ∧
    (b ≤ ENNReal.ofReal es → globalZeroNorm L 1 p t E ≤
        ENNReal.ofReal K₀ * (b + ENNReal.ofReal (CL / (cL*(gbar^2)⁻¹)))) := by
  have hf (W : Finset Blk) (l : Blk) : Regular (stepF₁ L e D.cov M.P u W l) :=
    (H.traceBound hk (Z := {l}) (i := l.lev) (by simp) ha).extract_regular D hL _ _ _
  let F := fun W l => (hf W l).choose
  have he : (fun W l φ => F W l φ) = stepF₁ L e D.cov M.P u :=
    funext fun W => funext fun l => (hf W l).choose_spec
  obtain ⟨hr,hr',hv,hv'⟩ := S.extractionStability δ u hδ hδ' hu
  have h₁ := (S.extractionBound _ _ hc J (stepF₀ L e D.cov M.P u) F _ hs hr).1
  have h₂ := (S.extractionBound _ _ hc J (stepF₀ L e D.cov M.P u) F _ hs hr').2
  rw [he] at h₁ h₂
  exact ⟨h₁ hv,h₂ hv'⟩

theorem regular_step (ho : Odd L) (hd : 0 ≤ scalingDimension e) (hg : 0 < gbar)
    (hh : 0 < activityRadius c gbar) (u : StepInput σ hσ)
    (hc : InCouplingRange A gbar (1/6) u.g u.m)
    (K w : ∀ X, Activity σ hσ X) (hs : SupportedOnPolymers L 0 (fun X => K X))
    (hw : SupportedOnPolymers L 0 (fun X => w X))
    (hf : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => K X) ≠ ⊤)
    (hv : globalFieldNorm L 0 0 (activityRadius c gbar) κ (fun X => w X) ≠ ⊤) :
    ∃ P : ∀ l : Blk, DoubleActivity σ hσ {l}, IsLocalP L e D.cov u.g u.m P ∧
      (∀ l : Blk, l.lev = 0 → ∀ φ, Measurable
        (fun ζ : Sm => P l (restrictSmooth σ hσ {l} ζ) φ)) ∧
      ∀ z : ℂ, ∃ J : ∀ X, Activity σ hσ X,
        (fun X => (J X).toFun) = fluctuationFor L ho e D.cov M.P u.g u.m
          (fun X => (perturb K w z X).shift) P ∧
        SupportedOnPolymers L 1 (fun X => J X) ∧
        (∀ Z, Regular (extractBackground L e D.cov M.P u J Z)) ∧
        SupportedOnPolymers L 1 (extractBackground L e D.cov M.P u J) := by
  obtain ⟨P,hP,hm⟩ := H.exists_localP hk ha u.g u.m
  refine ⟨P,hP,hm,fun z => ?_⟩
  have h₁ := (perturb_le K w L 0 0 (activityRadius c gbar) κ (referenceRadius L e) z).1
  have ht := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hf,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv⟩) h₁
  have hr := H.fluctuation_regular hk ha ho hd hg hc hh _ (perturb_supported hs hw z) ht hP
  let J := fun X => (hr X).choose
  refine ⟨J,funext fun X => (hr X).choose_spec,?_,H.background_regular hk ha ho u J,
    extractionFor_supported _ _ _ _ _ _ _ _⟩
  intro X hx φ
  change (hr X).choose.toFun φ = 0
  rw [(hr X).choose_spec]
  exact fluctuationFor_supported _ _ _ _ _ _ _ _ _ X hx φ

end LocalEstimates
end
end ConformalPhi4.BMS

namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Critical
open BMS Tiling
noncomputable section
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}

set_option maxHeartbeats 800000 in
theorem regular_line (H : A.Critical g m) (he : P.A*ε ≤ 1) (k : ℕ)
    (w : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X)
    (hw : SupportedOnPolymers P.L 0 (fun X => w X))
    (hv : globalFieldNorm P.L 0 0 A.S.rg.h P.κ (fun X => w X) ≠ ⊤) :
    let u := A.input g m k
    let d := A.J.D.cov
    let μ := A.J.M.P
    ∃ (K : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X) (Q : ∀ l : Blk, DoubleActivity A.S.rg.σ A.S.rg.hσ {l}),
      (fun X => (K X).toFun) = A.bulkInput g m k ∧ IsLocalP P.L ε d u.g u.m Q ∧
      (∀ l : Blk, l.lev = 0 → ∀ φ, Measurable
        (fun ζ : Sm => Q l (restrictSmooth A.S.rg.σ A.S.rg.hσ {l} ζ) φ)) ∧
      ∀ z : ℂ, ∃ J : ∀ X, Activity A.S.rg.σ A.S.rg.hσ X,
        (fun X => (J X).toFun) = fluctuationFor P.L P.odd ε d μ u.g u.m
          (fun X => (perturb K w z X).shift) Q ∧
        SupportedOnPolymers P.L 1 (fun X => J X) ∧
        (∀ Z, Regular (extractBackground P.L ε d μ u J Z)) ∧
        SupportedOnPolymers P.L 1 (extractBackground P.L ε d μ u J) := by
  intro u d μ
  obtain ⟨K,hK⟩ := H.represents k
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hf : globalFieldNorm P.L 0 0 A.S.rg.h P.κ (fun X => K X) ≠ ⊤ := by
    rw [hK]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) (H.input_bounds he k).1
  have hh : 0 < A.S.rg.h := mul_pos P.cp (Real.rpow_pos_of_pos A.S.pos _)
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  obtain ⟨Q,h₁,h₂,h₃⟩ := A.local_est.regular_step P.κp.le A.alpha_nonneg P.odd hd
    A.S.pos hh u (H.couplings he k) K w hs hw hf hv
  exact ⟨K,Q,hK,h₁,h₂,h₃⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Critical
