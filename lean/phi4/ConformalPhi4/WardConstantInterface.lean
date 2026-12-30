import ConformalPhi4.WardConstantPart

/-! ConstantPart on the actual normalized layer. The source-dependent
map is an independent field of Transport. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp
namespace Frame
variable (F : Frame A g m C B)
local notation "OddZ" => A.Center (-1)
local notation "EvenZ" => A.Center 1
local notation "U" => A.V Δ₀
open Abstract

def realStar (A : D.Dynamics P ε) : Seminorm ℝ A.RealV :=
  Anchored.starNorm.comp (A.realSpace Δ₀).subtype

def assemblePart {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l l' : Layer X} {K J S t e r re c : ℝ} (T : Transport l l' K J S e t)
    (a : X →ₗ[ℝ] ℝ) (q f E : X →ₗ[ℝ] X) (u : X) (z : Seminorm ℝ X)
    (hs : l.star = z) (hs' : l'.star = z) (he : l.even = E) (he' : l'.even = E)
    (hf : T.free = f) (hu : l'.unit = u) (hJ : c ≤ J)
    (hi : ∀ v, f v = a v • u + q v) (ha : ∀ v, a (E v) = a v)
    (hq : ∀ v, q (E v) = E (q v))
    (hb : ∀ v, |a v| ≤ c * max (z v) (e^2*‖v‖) ∧ |a v| ≤ c * ‖v‖ ∧
      ‖q v‖ ≤ r*‖v‖ ∧ max (z (q v)) (e^2*‖q v‖) ≤ r * max (z v) (e^2*‖v‖))
    (hE : ∀ v, E v = v → ‖q v‖ ≤ re*‖v‖) : ConstantPart T r re := by
  refine ⟨a,q,?_,?_,?_,?_,?_⟩
  · intro v; rw [hf,hu,hi,sub_self]; exact Submodule.zero_mem _
  · intro v; rw [he,ha]
  · intro v; rw [he,he',hq]
  · intro v
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hb v
    rw [Layer.mix,Layer.mix,hs,hs']
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hJ ((apply_nonneg z v).trans (le_max_left _ _))),
      h₂.trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)),h₃,h₄⟩
  · rw [he]; exact hE

def constantPart (hc : SmallScalar P B ε) (k : ℕ) :
    letI := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    letI := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
      (κ := P.κ) (y := Δ₀) P.odd.pos
    ∀ {l l' : Layer A.RealV} {K J S t : ℝ} (T : Transport l l' K J S ε t),
      l.star = realStar A → l'.star = realStar A →
      l.even = A.realEven → l'.even = A.realEven →
      T.free = F.freeR k → l'.unit = F.unitR (k+1) → scalarPrice P ≤ J →
      ConstantPart T (Abstract.rate P.L (scalingDimension ε))
        (Abstract.rate P.L (scalingDimension ε) * Abstract.shell P.L (scalingDimension ε)) := by
  let := Anchored.normedAdd (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  let := Anchored.normedSpace (hσ := A.S.rg.hσ) (h := A.S.rg.h) (t := A.S.rg.t)
    (κ := P.κ) (y := Δ₀) P.odd.pos
  intro l l' K J S t T hs hs' he he' hf hu hJ
  exact assemblePart (X := A.RealV) T (F.scalarR k) (F.restR k) (F.freeR k) A.realEven
    (F.unitR (k+1)) (realStar A) hs hs' he he' hf hu hJ (F.identityR k) (F.scalarR_even k)
    (F.restR_even k) (F.scalar_bounds hc k) (F.even_gain hc k)

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
