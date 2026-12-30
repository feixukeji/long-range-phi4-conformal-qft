import ConformalPhi4.WardMobileStep

/-! A genuine projected trajectory on a moving support, after a finite
prefix of source steps. -/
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
variable {F} (G : Context F U)
variable {j : E3 → ℝ} {X : Finset Blk} (hX : IsPoly P.L 0 X)
  (hx : y ∈ X) (h₈ : X.card ≤ 8) (hj : Located X j)
  (hT : 0 ≤ T) (ht : mass j ≤ T * Abstract.shell P.L (scalingDimension ε)^l)
  (hR : RegionSmall P B ε) (hk : mobilePrice P (sourceBound U.src T) T ≤ K)
open Anchored

include hX hx h₈ in
theorem mobile_regions (i : ℕ) :
    IsPoly P.L 0 (regionAt P.L X i) ∧ anchorAt P.L y i ∈ regionAt P.L X i ∧
      (regionAt P.L X i).card ≤ 8 := by
  induction i with
  | zero => exact ⟨hX,hx,h₈⟩
  | succ i ih =>
    rw [regionAt_succ,anchor_step]
    exact ⟨next_poly ih.1,next_mem _ ih.2.1,(next_card _ _).trans ih.2.2⟩

structure MobilePath (A : D.Dynamics P ε) (g m C B : ℝ)
    (n : ℕ) (y : Blk) (X : Finset Blk) (j : E3 → ℝ) (a : ℝ) where
  W : ∀ i, MobileStep A g m C B (n+i) (anchorAt P.L y i) (regionAt P.L X i)
    (sourceAt P.L (scalingDimension ε) j i) a
  c : ℕ → ℝ
  w : ∀ i, RealAt A (anchorAt P.L y i)
  at_region : ∀ i, AtMark A 0 (regionAt P.L X i) (w i).val.val
  scalar : ∀ i, c (i+1) - c i = (W i).scalar (w i).val
  update : ∀ i, (w (i+1)).val = (W i).update (c i) (w i).val

include G hX hx h₈ hj hT ht in
theorem Context.mobile_path (n : ℕ) (u : RealAt A y) (hu : AtMark A 0 X u.val.val) :
    ∃ V : MobilePath A g m C B n y X j (sourceBound U.src T),
      V.c 0 = 0 ∧ V.w 0 = u := by
  have h₁ (i : ℕ) := (located_iterate hj P.odd (scalingDimension ε) i).1
  have h₂ (i : ℕ) : mass (sourceAt P.L (scalingDimension ε) j i) ≤ T :=
    (mass_from ht A i).trans (mul_le_of_le_one_right hT
      (pow_le_one₀ (shell_bounds A).1.le (shell_bounds A).2.le))
  let W (i : ℕ) :=
    let h := mobile_regions hX hx h₈ i
    Classical.choice (G.mobile (h₁ i) (h₂ i) h.1 h.2.1 h.2.2 (n+i))
  let p : ∀ i, ℝ × RealAt A (anchorAt P.L y i) :=
    Nat.rec (motive := fun i => ℝ × RealAt A (anchorAt P.L y i))
      (0,u) (fun i z => (z.1 + (W i).scalar z.2.val,
        ⟨(W i).update z.1 z.2.val,(W i).real F z.1 z.2⟩))
  refine ⟨⟨W,fun i => (p i).1,fun i => (p i).2,?_,?_,fun i => rfl⟩,rfl,rfl⟩
  · intro i
    induction i with
    | zero => exact hu
    | succ i ih =>
      rw [regionAt_succ]
      exact (W i).supported F G.ready.source (h₁ i) (h₂ i) (mobile_regions hX hx h₈ i).1
        (p i).2.val ih (p i).1
  exact fun i => add_sub_cancel_left _ _

namespace MobilePath
variable (V : MobilePath A g m C B n y X j (sourceBound U.src T))

def total (i : ℕ) := Anchored.size (V.w i).val
def part (i : ℕ) := Anchored.size (Anchored.even (V.w i).val)

lemma part_le (i : ℕ) : V.part i ≤ V.total i := by
  unfold total part
  rw [Anchored.even_apply,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [map_add_le_add Anchored.size (V.w i).val (Anchored.flip (V.w i).val),
    flip_size_le (V.w i).val]

include F hX hx hT ht hR hk in
theorem recursion :
    Abstract.MarkRecursion K σ ρ₀ l V.c V.total V.part := by
  have h (i : ℕ) := (V.W i).estimates F (anchor_level P.L (hX.2 _ hx) i)
    hR (sourceBound_pos _ _).le hT (pow_nonneg (shell_bounds A).1.le _) (mass_from ht A i)
    hk (V.c i) (V.w i)
  refine ⟨fun i => apply_nonneg _ _,V.part_le,?_,?_,?_⟩
  · intro i
    rw [V.scalar]; exact (h i).1
  · intro i
    rw [total,V.update]; exact (h i).2.1
  · intro i
    rw [part,V.update]; exact (h i).2.2

end MobilePath
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
