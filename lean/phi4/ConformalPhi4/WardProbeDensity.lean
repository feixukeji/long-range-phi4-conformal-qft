import ConformalPhi4.WardProbeContact
import ConformalPhi4.WardProbeCompare

/-! Exact integrands on a box containing the origin, with the
denominator included as the empty insertion. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open Wick FluctuationLaw
variable (hx : Δ₀ ∈ X) (p : Option Power)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X

def probeScalar : Option Power → ℝ → ℝ → ℝ
  | none => fun _ _ => 1
  | some j => j.poly

def bareProbe (F : Frame A g m C B) (X : Finset Blk) (n : ℕ) : Option Power → Data A
  | none => baseUnit A g m n X
  | some j => baseContact A g m n X (F.vectorAt n j)

def fullProbe (F : Frame A g m C B) (X : Finset Blk) (n : ℕ) : Option Power → Data A
  | none => unitMark A g m n X
  | some j => contact A g m n X (F.vectorAt n j).val

def barePrice (P : Plan N) : Option Power → ℝ
  | none => 1
  | some j => readPrice P j

lemma barePrice_pos (P : Plan N) (p : Option Power) : 0 < barePrice P p := by
  cases p with
  | none => exact one_pos
  | some j => exact readPrice_pos P j

include hX hx F in
lemma strip_probe (n : ℕ) :
    Stripped A X (F.fullProbe X n p) (F.bareProbe X n p) (fillPrice P X * barePrice P p) := by
  cases p with
  | none =>
    rw [barePrice,mul_one]
    exact strip_unit (F := F) hX n
  | some j => exact strip_wick (F := F) hX hx j n

open Polymer Ins BMS.Spatial
include F in
theorem bare_probe_at (n : ℕ) (φ : VX) :
    F.bareProbe X n p X φ =
      (probeScalar p ((A.J.D.C:E3 → ℝ) 0) (evaluate ⟨Δ₀,hx⟩ 0 φ) : ℂ) *
        Complex.exp (-potentialAt A g m n X φ) := by
  rw [← physical_product]
  cases p with
  | none =>
    rw [probeScalar,Complex.ofReal_one,one_mul,bareProbe,baseUnit,BMS.Unit.pureWeight,if_pos rfl]
  | some j =>
    let v := F.vectorAt n j
    have he (Z) : (A.representative v Z).toFun = A.wickData g m n Δ₀ 0 j Z :=
      congrFun ((rep_eq v).trans (F.vector n j).eq) Z
    have hs (Z) (hz : Z ≠ {Δ₀}) : (A.representative v Z).toFun = fun _ => 0 :=
      (he Z).trans (Wick.off hz)
    have hmul : X \ {Δ₀} = X.erase Δ₀ := by ext; simp [and_comm]
    rw [bareProbe,baseContact,Fill.bare_single P.odd hx hs,if_pos rfl,hmul,
      ← mul_prod_erase X (BMS.Unit.cell _ φ) hx,← mul_assoc]
    refine congrArg (· * _) ?_
    rw [readSub,dif_pos (singleton_subset_iff.mpr hx),he,wickData,at_anchor,Wick.mark,Wick.poly,
      evaluate,trace_restrictField _ _ _ _ origin_cube,BMS.Unit.cell,dif_pos hx]
    rfl

def shifted (A : D.Dynamics P ε) (X : Finset Blk) (n : ℕ) (f : Test) (ζ : Sm) :=
  restrictSmooth A.S.rg.σ A.S.rg.hσ X ζ +
    restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)

lemma shifted_value (A : D.Dynamics P ε) (n : ℕ) (f : Test) (ζ : Sm) :
    evaluate ⟨Δ₀,hx⟩ 0 (shifted A X n f ζ) =
      (ζ : E3 → ℝ) 0 + (offset A n f : E3 → ℝ) 0 := by
  rw [shifted,eval_add _ _ _ origin_cube,evaluate,trace_restrictSmooth _ _ _ origin_cube,
    show (zeroIndex 2).val = 0 from rfl,pa_zero]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
