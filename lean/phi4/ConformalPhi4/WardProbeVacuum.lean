import ConformalPhi4.WardProbeRatio

/-! The vacuum subtraction on the single marked block. -/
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
variable {b₀ : ℕ} (hB : X.card ≤ b₀) (hj : Located X (f ∘ euclid))
  (hm : mass (f ∘ euclid) ≤ T)

lemma no_test : TestAt 0 0 0 (0 : Test) := by
  refine ⟨?_,le_rfl,fun α _ z => ?_⟩
  · simp
  have h : Initial.raw (0:Test) = 0 := rfl
  rw [h,map_zero]
  simp

lemma no_translate (A : D.Dynamics P ε) (n : ℕ) (u : Data A) :
    translate A (offset A n 0) u = u := by
  have h : offset A n 0 = 0 := by
    apply Subtype.ext
    funext z
    have he := H_shift D (dim_lower A) P.L1.le n 0 z
    rw [show (offset A n 0 : E3 → ℝ) z = _ from he]
    simp
  funext Y φ
  rw [translate,h,map_zero,add_zero]

include G in
lemma Context.center_collect (n : ℕ) (v : A.V Δ₀) :
    finalValue A g m n 1 0 (contact A g m n {Δ₀} v.val) =
      finalValue A g m n 1 0 v.val := by
  have h₀ := source_input (show Δ₀.lev = 0 from rfl) v
  have h₁ : Volume.Input A P.κ {Δ₀} (A.representative v) :=
    ⟨h₀.1,h₀.2.1,by rw [show values (A.representative v) = v.val from rep_eq _]; exact (Anchored.spec v).field,h₀.2.2.2⟩
  have h := G.links.early.collect n 1 {Δ₀} 0 (located_zero _) _ h₁ Δ₀ rfl
  have he := G.links.early.touch n 1 {Δ₀} 0 (located_zero _) _ h₀ Δ₀
    (mem_singleton_self _) Δ₀ rfl (tch_refl P.odd.pos _) (F.unit n)
  change pairRead _ _ _ _ _ _ _ (F.unitR n).val.val = 0 at he
  rw [F.unit_data] at he
  rw [he,Complex.zero_re,zero_add,show values (A.representative v) = v.val from rep_eq _] at h
  exact h

def vacuumPrice (D : DCutoff) (U : PairPlan P) := quotientPrice D U 0 0 2 1 1

include G hS in
theorem Context.vacuum (n : ℕ) (j : Power) :
    |finalValue A g m n 1 0 (F.vectorAt n j).val - j.poly (missing A) 0| ≤
      vacuumPrice D U * ε^(1/2:ℝ) := by
  have h₀ : F.probeValue {Δ₀} n 0 none = 1 := by
    rw [probeValue,no_translate,fullProbe]
    exact G.links.normalized n 1
  have h₁ : F.probeValue {Δ₀} n 0 (some j) = finalValue A g m n 1 0 (F.vectorAt n j).val := by
    rw [probeValue,no_translate,fullProbe]
    exact G.center_collect n _
  have h := G.quotient (X := {Δ₀}) (single_poly _ rfl) no_test
    (r := 2) (by norm_num) hS (mem_singleton_self _) (some j) (b₀ := 1) (by simp)
    (located_zero _) (T := 0) (show mass 0 ≤ 0 by simp [mass]) n one_pos (by rw [h₀]; norm_num)
  have he : probeMean A 0 n 0 = 0 := by simp [probeMean]
  rw [h₀,h₁,div_one,prediction,he,probeScalar] at h
  exact h

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
