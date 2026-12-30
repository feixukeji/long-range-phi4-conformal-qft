import ConformalPhi4.WardPairPlan

/-! Raw two-mark bounds at weight 11. In the second inequality the
second input still has its own reference-jet norm. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 1400000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics Joint
attribute [local irreducible] Dg

namespace PairPlan
section
variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  {a : ℝ} (ha : a = P.κ ∨ a = 2*P.κ)
  (hk : Input A a B k) {l : Family A} {B' : Finset Blk}
  (hl : Input A a B' l) {j : E3 → ℝ} (hj : Ward1.BC j)
  {t : ℝ} (ht : mass j ≤ t)

def charge (U : PairPlan P) (A : D.Dynamics P ε) (v : Family A) :=
  ENNReal.ofReal U.src.K₂ * mixedInput v P.L A.S.rg.h A.S.rg.t (2*P.κ)

include R H ha hk hl hj ht in
theorem Ready.at_roots_any (n : ℕ) {x : Blk} (hy : y ∈ B) (hx : x ∈ B') :
    let W := merge A g m n j (values k) (values l)
    let q := ENNReal.ofReal (U.rate t)
    SupportedOnPolymers P.L 1 W ∧ Joint.At (up (L := P.L) y) W ∧
    Joint.At (up (L := P.L) x) W ∧ (∀ X, Regular (W X)) ∧
    large A 1 11 P.κ W ≤ q * large A 0 0 a (values k) * large A 0 0 a (values l) ∧
    star A 1 11 W ≤ q * U.charge A k * U.charge A l := by
  intro W q
  obtain ⟨K,hK⟩ := H.represents n
  obtain ⟨⟨_,Q⟩,⟨_,_,_,Q'⟩,_⟩ := R.source.orbit A
  obtain ⟨h₀,hS⟩ := R.extract A
  obtain ⟨hs,hf,hz⟩ := bulk_finite H R.source.small (K := K) hK
  obtain ⟨h₁,h₂⟩ := R.gates H (K := K) hK
  have hk' := hk.double ha
  have hl' := hl.double ha
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hr := factor_noise A.J.M hj ht
  have h := Joint.Pair.crossing_bound (L := P.L) (e := ε) Q (by linarith [P.κp]) A.alpha_nonneg
    A.radius_pos (H.couplings R.source.small n) Q' hr A.S.pos hd A.double_scale hs hk'.2.1.1
    (hk'.off hy) hf hk'.2.2.1 hz hk'.2.2.2 U.src.large U.bp U.root h₀ hS P.κp.le
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm n) P.kp U.cp U.sp U.rp U.budget
    hl'.2.1.1 (hl'.off hx) hl'.2.2.1 hl'.2.2.2
  have he : W = _ := R.source.crossing_eq H (K := K) hK hk' hy hl' hj
  unfold q rate
  rw [he,ENNReal.ofReal_mul (div_nonneg (by norm_num) U.bp.le)]
  obtain ⟨h₃,h₄,h₅,h₆,hf',ht'⟩ := h
  refine ⟨h₃,h₄,h₅,h₆,(hf' h₁).trans ?_,(ht' h₂).trans_eq ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (large_double ha) zero_le)
      (large_double ha) zero_le zero_le
  · rw [← mul_assoc (ENNReal.ofReal (8/U.β))]; rfl

include R H ha hk hl hj ht in
theorem Ready.pinned_any (n : ℕ) :
    let W := merge A g m n j (values k) (values l)
    let q := ENNReal.ofReal (U.rate t)
    AtMark A 1 (cover P.L B ∪ cover P.L B') W ∧
    large A 1 11 P.κ W ≤ q * large A 0 0 a (values k) * large A 0 0 a (values l) ∧
    star A 1 11 W ≤ q * U.charge A k * U.charge A l := by
  intro W q
  obtain ⟨y,hy⟩ := hk.1.1.1
  obtain ⟨x,hx⟩ := hl.1.1.1
  have h {a b : Blk} (ha' : a ∈ B) (hb : b ∈ B') := R.at_roots_any H ha hk hl hj ht n ha' hb
  obtain ⟨hs,_,_,hr,hb⟩ := h hy hx
  refine ⟨⟨hs,?_,hr⟩,hb⟩
  intro X hn φ
  obtain ⟨z,hz,hm⟩ := not_subset.mp hn
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (h hi hx).2.1 X hm φ
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (h hy hi).2.2.1 X hm φ

end

variable {U : PairPlan P} (R : U.Ready D ε) (H : A.Critical g m)
  (hk : Input A P.κ B k) {l : Family A} {B' : Finset Blk}
  (hl : Input A P.κ B' l) {j : E3 → ℝ} (hj : Ward1.BC j)
  {t : ℝ} (ht : mass j ≤ t)

include R H hk hl hj ht in
theorem Ready.at_roots (n : ℕ) {x : Blk} (hy : y ∈ B) (hx : x ∈ B') :
    let W := merge A g m n j (values k) (values l)
    let a := ENNReal.ofReal (U.rate t)
    SupportedOnPolymers P.L 1 W ∧ Joint.At (up (L := P.L) y) W ∧
    Joint.At (up (L := P.L) x) W ∧ (∀ X, Regular (W X)) ∧
    large A 1 11 P.κ W ≤ a * large A 0 0 P.κ (values k) * large A 0 0 P.κ (values l) ∧
    star A 1 11 W ≤ a * U.charge A k * U.charge A l :=
  R.at_roots_any H (.inl rfl) hk hl hj ht n hy hx

include R H hk hl hj ht in
theorem Ready.pinned (n : ℕ) :
    let W := merge A g m n j (values k) (values l)
    let a := ENNReal.ofReal (U.rate t)
    AtMark A 1 (cover P.L B ∪ cover P.L B') W ∧
    large A 1 11 P.κ W ≤ a * large A 0 0 P.κ (values k) * large A 0 0 P.κ (values l) ∧
    star A 1 11 W ≤ a * U.charge A k * U.charge A l :=
  R.pinned_any H (.inl rfl) hk hl hj ht n

end PairPlan
end
end ConformalPhi4.Volume

