import ConformalPhi4.Volume.Recursion
import ConformalPhi4.Volume.Propagate

/-! One and two marked activities for the same finite-volume recursion.
Lift agreement is required only on the children of the region in question. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Classical

local instance (priority := high) marksEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {X : Finset (Site a)} {f : Site a → Grid} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm} {j : E3 → ℝ}
  {k k' : Data A} {w w' : Activities (a*P.L)}

def weighted (A : D.Dynamics P ε) (a : ℕ) (j : E3 → ℝ) (φ : Sm)
    (w : Activities (a*P.L)) : Activities (a*P.L) :=
  fun Y => normalized (lawAt A a) j * inNoise (L := P.L) ε φ w Y

def torusOne (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (j : E3 → ℝ) (w : Activities (a*P.L)) : Activities a := fun X φ =>
  (actual a A g m n φ).linear (lawAt A a)
    (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))) (weighted A a j φ w) X

def torusMerge (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (j : E3 → ℝ) (w w' : Activities (a*P.L)) : Activities a := fun X φ =>
  (actual a A g m n φ).joint (lawAt A a)
    (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))) (weighted A a j φ w)
    (inNoise (L := P.L) ε φ w') X

omit [NeZero a] in
lemma Copy.const_mul {K H : Sm → ℂ} {L : ℕ} (h : Copy L X f K H) (z : ℂ) :
    Copy L X f (z • K) (z • H) :=
  ⟨fun ζ hζ => congrArg (z * ·) (h.1 ζ hζ),h.2.const_mul z⟩

variable (hx : Lift X f) (hc : Conn Adj X) (ha : 29 ≤ a) (h : A.Critical g m)
    (n : ℕ) (hp : φ ∈ periodicSet a) (hj : Ward1.BC j) (hs : Inside j (liftedRegion P.L X f))
    (hm : Matches A w k X f) (hr : ∀ Y, Regular (k Y))
    (hm' : Matches A w' k' X f) (hr' : ∀ Y, Regular (k' Y))
include hx hc ha h hp hj hs hm hr

theorem Lift.corners (hm' : Matches A w' k' X f) (hr' : ∀ Y, Regular (k' Y)) (u v : ℂ) :
    (actual a A g m n φ).output (lawAt A a)
      (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L)) +
        u • weighted A a j φ w + v • inNoise (L := P.L) ε φ w') X =
    evalData A (corner A g m n j k k' u v) (X.image (upper f)) φ := by
  refine hx.actual_corner hc ha h n hp (lawAt_spec A a) _ _ _ _ _ ?_
  intro Y hy
  have b₀ := (hx.matches_bulk ha h n).copy (regular_bulk h n) hp Y hy
  have b₁ := (hx.weight A (by omega) (lawAt_spec A a) hj hs).mul (hm.copy hr hp Y hy)
  have b₂ := hm'.copy hr' hp Y hy
  have he := (b₀.add (b₁.const_mul u)).add (b₂.const_mul v)
  unfold fineCorner
  simp only [mul_assoc]
  exact he

theorem Lift.one_eq :
    torusOne a A g m n j w X φ =
      evalData A (relabelRemainder P.L 0 1 (oneMark A g m n j k)) (X.image (block 0 ∘ f)) φ := by
  have hz : Matches A 0 0 X f := fun _ _ _ _ => rfl
  have hr₀ : ∀ Y, Regular ((0 : Data A) Y) := fun _ => Regular.const _
  have he := hx.corners hc ha h n hp hj hs hm hr hz hr₀
  have h₁ := he 1 0
  have h₀ := he 0 0
  simp only [one_smul,zero_smul,add_zero] at h₁ h₀
  rw [hx.relabel hc,torusOne,Slice.linear,Pi.sub_apply,h₁,h₀]
  rfl

include hm' hr' in
theorem Lift.merge_eq :
    torusMerge a A g m n j w w' X φ =
      evalData A (relabelRemainder P.L 0 1 (merge A g m n j k k')) (X.image (block 0 ∘ f)) φ := by
  have he := hx.corners hc ha h n hp hj hs hm hr hm' hr'
  have h₁₁ := he 1 1
  have h₁₀ := he 1 0
  have h₀₁ := he 0 1
  have h₀₀ := he 0 0
  simp only [one_smul,zero_smul,add_zero] at h₁₁ h₁₀ h₀₁ h₀₀
  rw [hx.relabel hc,torusMerge,Slice.joint,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,
    h₁₁,h₁₀,h₀₁,h₀₀]
  rfl

end
end ConformalPhi4.Volume
