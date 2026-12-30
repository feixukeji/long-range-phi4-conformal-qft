import ConformalPhi4.WardMobileSequence

/-! Read the merged insertion at the second anchor. This changes
neither projected norm. -/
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
variable {U : PairPlan P} {K T J R : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open PairPlan (component)
open Joint
variable {δ : ℝ} {p : E3 → ℝ} (hy : y.lev = 0) (hp : Ward1.BC p)
  (ht : mass p ≤ T) (hd : δ = 0 ∨ BlockGap (cover P.L {y}) (cover P.L {Δ₀}) δ)
  (M : MergeMap A g m n p y Δ₀ (U.cost T * (2:ℝ)^(-δ/2)))
  {a₀ : ℝ} (Z : MergeMap A g m n 0 y Δ₀ a₀)
  (hu : U.Ready D ε) (H : A.Critical g m)


include hu H hy hp ht in
lemma second_anchor {a : ℝ} (M : MergeMap A g m n p y Δ₀ a)
    (w : RealAt A y) (v : A.RealV) :
    ∃ z : A.RealV, z.val.val = (M.map w.val v.val).val := by
  obtain ⟨ha,_⟩ := hu.pinned H (rep_input hy w.val) (rep_input rfl v.val) hp ht n
  have he : values (A.representative w.val) = w.val.val := rep_eq w.val
  have he' : values (A.representative v.val) = v.val.val := rep_eq v.val
  rw [he,he'] at ha
  have ht' : AtMark A 1 (cover P.L {Δ₀}) (merge A g m n p w.val.val v.val.val) :=
    ⟨ha.1,fun X hn => ha.2.1 X (fun h => hn (subset_union_right.trans h)),ha.2.2⟩
  have hb := relabel_support ht'
  have h₀ : nextRegion P.L {Δ₀} = {Δ₀} := by
    rw [nextRegion,cover,image_singleton,image_singleton]
    exact congrArg singleton (parent_origin P)
  rw [h₀,← rename_apply,← M.formula] at hb
  have h := Anchored.spec (M.map w.val v.val)
  let z : A.V Δ₀ := ⟨_,h.support,fun X hn => hb.2.1 X (mt singleton_subset_iff.mp hn),
    h.regular,h.field,h.star⟩
  exact ⟨⟨z,M.real H w.val v.val w.property v.property⟩,rfl⟩

lemma component_reanchor {z : Blk} {u : A.V y} {v : A.V z} (h : u.val = v.val) (o : Bool) :
    Anchored.size (component o u) = Anchored.size (component o v) := by
  have h' : ENNReal.ofReal (Anchored.size (component o u)) =
      ENNReal.ofReal (Anchored.size (component o v)) := by
    rw [Anchored.size_eq,Anchored.size_eq,PairPlan.component_val,PairPlan.component_val,h]
  exact (ENNReal.ofReal_eq_ofReal_iff (apply_nonneg _ _) (apply_nonneg _ _)).mp h'

include hu H hy hp ht in
lemma second_increment (c : ℝ) (z w : RealAt A y) (v : A.RealV) :
    ∃ u : A.RealV, u.val.val = (PairPlan.increment M Z c z.val w.val v.val).val := by
  obtain ⟨u₁,h₁⟩ := second_anchor hy hp ht hu H M w v
  obtain ⟨u₂,h₂⟩ := second_anchor hy hp ht hu H M z v
  obtain ⟨u₃,h₃⟩ := second_anchor hy (located_zero {y}).1 (le_rfl : mass 0 ≤ mass 0) hu H Z z v
  exact ⟨u₁ + c • (u₂-u₃),by simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,
    Submodule.coe_sub,h₁,h₂,h₃,PairPlan.increment,PairPlan.difference]⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
