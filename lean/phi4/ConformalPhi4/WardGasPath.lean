import ConformalPhi4.WardGasSmooth
import Mathlib.Analysis.Complex.RealDeriv

/-! Chain rule for a variation followed by the actual, finite
autonomous flow, evaluated on the unaveraged gas. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open Volume EndPoint FSp
open Ins Polymer Cluster Extraction
variable {Λ X : Finset Blk} (hΛ : Level Λ)
open private potential_add from ConformalPhi4.BMSPotentialUpdate

lemma pullback_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → E} {d : RG.DMap E E} (hp : RG.DAt p d) (hz : p 0 = 0)
    (x : E) {F : E → ℂ} (hf : NormDiff F) {c : ℂ}
    (h : HasDerivAt (fun t : ℝ => F (t • d x)) c 0) :
    HasDerivAt (fun t : ℝ => F (p (t • x))) c 0 := by
  have hl (v : E) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hd := hp.comp_hasDerivAt_of_eq 0 (hl x) (zero_smul _ _).symm
  have hw := (hf 0).hasFDerivAt
  have he := h.unique (hw.comp_hasDerivAt_of_eq 0 (hl (d x)) (zero_smul _ _).symm)
  rw [he]
  exact hw.comp_hasDerivAt_of_eq 0 hd (by simp [hz])

def stateGas (A : D.Dynamics P ε) (Λ : Finset Blk) (φ : Sm) (p : A.S.rg.Point) :=
  let u := A.S.rg.input p
  gasOn (Tch P.L) Λ (fun i => cellFactor u.g u.m (Frame.variance₀ A)
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {i} φ))
    (evaluated A φ (stepInputK P.L 0 (A.J.D.C:E3 → ℝ) u))

lemma state_line (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent) (t : ℝ) :
    stateGas A Λ φ (A.S.rg.vary (A.path g m n) (t • x)) = gasCurve A g m n Λ φ x t := by
  let s := A.S.rg
  have hk : (s.line (A.path g m n) (s.physical x) t).w = (A.input g m n).w := by
    rw [RG.line_real]
    change toWeighted ((A.path g m n).2.2.2 + 0).val = _
    rw [add_zero]; rfl
  unfold stateGas gasCurve RG.vary
  rw [← RG.line_real]
  refine congrArg₂ (gasOn (Tch P.L) Λ) rfl ?_
  funext X
  dsimp only [s] at hk
  rw [evaluated,stepInputK,hk]
  rfl

lemma varied_state (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (φ : Sm) (x : A.Tangent) :
    stateGas A Λ φ (A.S.rg.vary (A.path g m n) x) = gasCurve A g m n Λ φ x 1 := by
  have h := state_line (Λ := Λ) A g m n φ x 1
  erw [Complex.ofReal_one,one_smul] at h
  exact h

theorem Critical.iterate_gas_deriv (H : A.Critical g m) (hΛ : Level Λ)
    (n : ℕ) (φ : Sm) (x : A.Tangent) :
    HasDerivAt (fun t : ℝ => stateGas A Λ φ
      (A.J.flow.f^[n] (A.S.rg.vary (A.start g m) (t • x))))
      (gasVariation A g m n Λ φ (it H.tangent n x)) 0 := by
  obtain ⟨d,hd,he⟩ := H.tangent_iterate n
  have h' := H.gas_derivative hΛ n φ (it H.tangent n x)
  have h₀ : HasDerivAt (gasCurve A g m n Λ φ (it H.tangent n x))
      (gasVariation A g m n Λ φ (it H.tangent n x)) ((0:ℝ):ℂ) := by rw [Complex.ofReal_zero]; exact h'
  let F (v) := gasCurve A g m n Λ φ v 1
  have hl : HasDerivAt (fun t : ℝ => F (t • (it H.tangent n x))) (gasVariation A g m n Λ φ
      (it H.tangent n x)) 0 := by
    refine h₀.comp_ofReal.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact (varied_state A g m n φ _).symm.trans (state_line A g m n φ _ t)
  have hx : d x = it H.tangent n x := DFunLike.congr_fun he x
  have h₂ := pullback_line hd (RG.response_zero _ _ n) x (gas_smooth A g m n φ Λ)
    (c := gasVariation A g m n Λ φ (it H.tangent n x)) (by rw [hx]; exact hl)
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact (congrArg (stateGas A Λ φ) (RG.response_exact A.J (A.start g m) n (t • x)).symm).trans
    (varied_state A g m n φ _)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
