import ConformalPhi4.Point.Grid

/-! 移动前后的两种位置对其余根给出同一个分离尺度。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {n : ℕ} {x z : Fin n → R3} {e f : Finset (Fin n)} {i j : Fin n}
  {ν : Limit.Law} (d : Limit.PointCase F U ν)

open FSp EndPoint Polymer Extraction Dynamics.Frame
variable {hn : 2 ≤ n} {k : ℕ} {K : ℝ}
local notation "Δ" => scalingDimension ε

def neighbors (x z : Fin n → R3) (e : Finset (Fin n)) : Set Blk :=
  {y | ∃ j ∉ e, y = tile x j ∨ y = tile z j}

def Spaced (hn : 2 ≤ n) (x z : Fin n → R3) : Prop :=
  ∀ i j, j ≠ i → ∀ a ∈ ({x i,z i} : Set R3), ∀ b ∈ ({x j,z j} : Set R3),
    neighborDistance hn x i ≤ 2 * ‖a-b‖

lemma spaced_self (hn : 2 ≤ n) (x : Fin n → R3) : Spaced hn x x := by
  intro i j hj a ha b hb
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_self] at ha hb
  subst a; subst b
  exact (near_le hn _ hj).trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two)

structure Shift (hn : 2 ≤ n) (x z : Fin n → R3) (i : Fin n) : Prop where
  conf : x ∈ Conf (Fin n) R3
  center : x i = 0
  same : ∀ j, j ≠ i → z j = x j
  step : 4 * ‖z i‖ < neighborDistance hn x i

namespace Shift
variable (h : Shift hn x z i)
include h

lemma spaced : Spaced hn x z := by
  intro j k hne a ha b hb
  have hj : ‖x j - a‖ ≤ ‖z i‖ := by
    rcases ha with ha|ha
    · simp [ha]
    rw [Set.mem_singleton_iff] at ha
    subst a
    by_cases he : j = i
    · simp [he,h.center]
    simp [h.same _ he]
  have hk : ‖x k - b‖ ≤ ‖z i‖ := by
    rcases hb with hb|hb
    · simp [hb]
    rw [Set.mem_singleton_iff] at hb
    subst b
    by_cases he : k = i
    · simp [he,h.center]
    simp [h.same _ he]
  have hd : j = i ∨ k = i ∨ (a = x j ∧ b = x k) := by
    by_cases h₁ : j = i
    · exact .inl h₁
    by_cases h₂ : k = i
    · exact .inr (.inl h₂)
    exact .inr (.inr ⟨by simpa [h.same _ h₁] using ha,by simpa [h.same _ h₂] using hb⟩)
  have huv : ‖x j - x k‖ ≤ ‖x j-a‖ + (‖a-b‖ + ‖x k-b‖) := by
    rw [norm_sub_rev (x k) b]
    exact (norm_sub_le_norm_sub_add_norm_sub _ a _).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
  refine (near_le hn x hne).trans ?_
  rcases hd with rfl|rfl|⟨rfl,rfl⟩
  · linarith [h.step,near_le hn x hne]
  · have hh := near_le hn x hne.symm
    rw [norm_sub_rev] at hh
    linarith [h.step]
  exact le_mul_of_one_le_left (norm_nonneg _) one_le_two

lemma shift_near (j : Fin n) : neighborDistance hn x j ≤ 2 * neighborDistance hn z j := by
  obtain ⟨k,hk,he⟩ := near_chosen hn z j
  rw [he]
  exact h.spaced j k hk _ (by simp) _ (by simp)

lemma shifted_conf : z ∈ Conf (Fin n) R3 := by
  intro j k he
  by_contra hne
  have hh := h.spaced j k (Ne.symm hne) (z j) (by simp) (z k) (by simp)
  rw [he,sub_self,norm_zero,mul_zero] at hh
  exact (near_pos hn h.conf j).not_ge hh

lemma small_tiles (P : Plan N) (hs : ‖z i‖ < 1/4) : tile x = tile z := by
  funext j
  by_cases he : j = i
  · subst j
    rw [tile_zero P (by rw [h.center,norm_zero]; norm_num),tile_zero P (by linarith)]
  rw [tile,tile,h.same j he]

end Shift

lemma Spaced.away (P : Plan N) (h : Spaced hn x z)
    {w : R3} (hw : w = x i ∨ w = z i) :
    Away P (neighborDistance hn x i) 0 w.ofLp (neighbors x z {i}) := by
  rintro y ⟨j,hj,rfl|rfl⟩
  · refine ⟨_,tile_mem x j,?_⟩
    rw [ratio,pow_zero,div_one,location]
    exact h i j (by simpa using hj) w hw (x j) (by simp)
  refine ⟨_,tile_mem z j,?_⟩
  rw [ratio,pow_zero,div_one,location]
  exact h i j (by simpa using hj) w hw (z j) (by simp)

omit [NeZero P.L] in
lemma touching_points (hp : P.L > 0) (hne : j ≠ i) (hm : meets P.L (tile x) i j) :
    ‖x i - x j‖ ≤ 4 := by
  have ht : Tch P.L (tile x i) (tile x j) := by
    by_contra hn
    apply hm.resolve_left hne.symm
    intro a ha b hb
    rwa [mem_singleton.mp ha,mem_singleton.mp hb]
  have he (k) : |((tile x i).pos k : ℝ) - (tile x j).pos k| ≤ 1 := by
    exact_mod_cast ((tch_same hp 0 _ _).mp ht k)
  exact (cube_estimate (tile_mem x i) (tile_mem x j) he zero_le_one).trans_eq (by norm_num)

lemma Shift.groups_eq (P : Plan N) (h : Shift hn x z i) (hl : 8 < neighborDistance hn x i) :
    groupsAt P x = groupsAt P z := by
  have hi (j) (hj : j ≠ i) : ¬ meets P.L (tile x) i j ∧ ¬ meets P.L (tile z) i j := by
    constructor
    · intro hm
      linarith [near_le hn x hj,touching_points P.odd.pos hj hm]
    intro hm
    linarith [h.shift_near i,near_le hn z hj,touching_points P.odd.pos hj hm]
  have hh : meets P.L (tile x) = meets P.L (tile z) := by
    funext j k
    by_cases he : j = k
    · subst j; exact propext ⟨fun _ => .inl rfl,fun _ => .inl rfl⟩
    by_cases h₁ : j = i
    · subst j
      exact propext (iff_of_false (hi k (Ne.symm he)).1 (hi k (Ne.symm he)).2)
    by_cases h₂ : k = i
    · subst k
      exact propext (iff_of_false (fun hm => (hi j h₁).1 (meets_symm _ _ _ _ hm))
        (fun hm => (hi j h₁).2 (meets_symm _ _ _ _ hm)))
    unfold meets tch
    simp only [tile,h.same j h₁,h.same k h₂]
  rw [groupsAt,groupsAt,initialParts,initialParts,hh]

end
end ConformalPhi4.Point
