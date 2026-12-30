import ConformalPhi4.WardOddResponse
import ConformalPhi4.WardFrameChart

/-! The bare derivative at the tiling center belongs to the odd
coordinate space, including the reflection condition on all traces. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open Dichotomy
variable {F} (G : Context F U) {a t : ℝ}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "O" => A.Center (-1)
local notation "E" => A.Center 1
local notation "Z₁" => ℝ × O
local notation "Z₂" => ℝ × ℝ × E
variable (F)
open Wick

lemma derivative_on {X : Finset Blk} (hx : X = {Δ₀}) (h : Δ₀ ∈ X)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    derivativeData A g m Δ₀ 0 X φ =
    slope ⟨Δ₀,h⟩ 0 g m (variance₀ A) φ * Complex.exp (-potentialAt A g m 0 X φ) := by
  subst X
  rw [derivativeData,pin_self]
  rfl

lemma derivative_symmetric (A : D.Dynamics P ε) (g m : ℝ) (i : Fin 3) :
    Mirror.Symmetric i (derivativeData A g m Δ₀ 0) := by
  intro X φ ψ hr
  have hzero : Mirror.mirror i {Δ₀} = {Δ₀} := by
    rw [Mirror.mirror,image_singleton,Mirror.reflect_origin]
  by_cases hx : X = {Δ₀}
  · have h : Δ₀ ∈ X := by rw [hx]; simp
    have hy : Mirror.mirror i X = {Δ₀} := by rw [hx,hzero]
    have h' : Δ₀ ∈ Mirror.mirror i X := by rw [hy]; simp
    rw [derivative_on hy h',derivative_on hx h]
    unfold Wick.slope potentialAt
    rw [origin_trace ⟨Δ₀,h⟩ rfl ⟨Δ₀,h'⟩ rfl hr,hr.match_potential rfl]
  · have hy : Mirror.mirror i X ≠ {Δ₀} :=
      fun he => hx (Mirror.injX i (he.trans hzero.symm))
    rw [derivativeData,pin_off _ hx,pin_off _ hy]

theorem derivative_center :
    ∃ z : Z₁, (F.readOdd 0 z).val = derivativeData A g m Δ₀ 0 ∧
      Spare (F.readOdd 0 z) (derivativePrice A g m) ∧ z.1 = 0 := by
  obtain ⟨v,hv,hp,hs⟩ := F.derivative_input rfl origin_cube
  have hc : v.val ∈ A.physical Δ₀ (-1) := by
    refine ⟨v.property,?_,?_⟩
    · rw [hv]; exact derivative_symmetric A g m
    · apply Subtype.ext
      funext X φ
      rw [Anchored.flip_val,Submodule.coe_smul_of_tower,Pi.smul_apply,Pi.smul_apply,hp,
        Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one]
      rfl
  let z : Z₁ := (0,⟨v.val,hc⟩)
  have hz : F.readOdd 0 z = v.val := by rw [readOdd_apply]; simp [z]
  exact ⟨z,by rw [hz,hv],by rw [hz]; exact hs,rfl⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
