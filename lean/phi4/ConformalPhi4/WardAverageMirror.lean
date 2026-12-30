import ConformalPhi4.WardAveragePair

/-! The sum over all neighboring blocks has exact coordinate
reflection symmetry, including the term in the central block. -/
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
open Wick
variable {X : Finset Blk}
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
open Mirror

def averageSum (A : D.Dynamics P ε) (g m : ℝ) :=
  ∑ y ∈ blocks 1, averageDataAt A g m y

lemma reflected_blocks (i : Fin 3) : mirror i (blocks 1) = blocks 1 := by
  have h (x : Blk) (hx : x ∈ blocks 1) : reflectBlock i x ∈ blocks 1 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have h₀ := mem_blocks.mp (show Blk.mk 0 u ∈ blocks 1 from mem_image_of_mem _ hu)
    refine mem_blocks.mpr fun a => ?_
    by_cases ha : a = i <;> simpa [reflectBlock,ha] using h₀ a
  exact Subset.antisymm (image_subset_iff.mpr h) (fun x hx =>
    mem_image.mpr ⟨_,h _ hx,twice i x⟩)

lemma average_on (h : X = {Δ₀,y}) (h₀ : Δ₀ ∈ X) (hy : y ∈ X) (φ : VX) :
    averageDataAt A g m y X φ =
      slope ⟨Δ₀,h₀⟩ 0 g m (variance₀ A) φ *
        avgSlope ⟨y,hy⟩ D.shell g m (variance₀ A) φ * Complex.exp (-potentialAt A g m 0 X φ) := by
  subst X; rw [averageDataAt,pin_self]; rfl

lemma average_reflect (i : Fin 3) (y : Blk) (φ : VX)
    (ψ : BMS.Field A.S.rg.σ A.S.rg.hσ (mirror i X)) (hr : Rel i φ ψ) :
    averageDataAt A g m (reflectBlock i y) (mirror i X) ψ = averageDataAt A g m y X φ := by
  have hm : mirror i {Δ₀,y} = {Δ₀,reflectBlock i y} := by
    rw [mirror,image_insert,image_singleton,reflect_origin]
  by_cases h : X = {Δ₀,y}
  · have h' : mirror i X = {Δ₀,reflectBlock i y} := by rw [h,hm]
    have h₀ : Δ₀ ∈ X := by simp [h]
    have h₀' : Δ₀ ∈ mirror i X := by simp [h']
    have hy : y ∈ X := by simp [h]
    have hy' : reflectBlock i y ∈ mirror i X := (Mirror.mem _ _ _).mpr hy
    rw [average_on h' h₀' hy',average_on h h₀ hy,avgSlope_reflect ⟨y,hy⟩ D ⟨_,hy'⟩ rfl hr]
    unfold Wick.slope potentialAt
    rw [origin_trace ⟨Δ₀,h₀⟩ rfl ⟨Δ₀,h₀'⟩ rfl hr,hr.match_potential rfl]
  have h' : mirror i X ≠ {Δ₀,reflectBlock i y} := fun e => h (injX i (e.trans hm.symm))
  rw [averageDataAt,averageDataAt,pin_off _ h',pin_off _ h]

theorem average_symmetric (A : D.Dynamics P ε) (g m : ℝ) (i : Fin 3) :
    Symmetric i (averageSum A g m) := by
  intro X φ ψ hr
  simp only [averageSum,Finset.sum_apply]
  conv_lhs => rw [← reflected_blocks i,sum_image (inj i).injOn]
  exact sum_congr rfl fun y _ => average_reflect i y φ ψ hr

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
