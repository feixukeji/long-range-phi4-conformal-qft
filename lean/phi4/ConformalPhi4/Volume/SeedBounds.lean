import ConformalPhi4.Volume.SeedNorm

/-! Bounds at the unit anchor, including the full contact correction. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a] {B : Finset Blk} {w : Sequence}
open Polymer Extraction Ins Cluster

lemma unit_carries (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) :
    Carries (unitSeed A g m n B a) B := by
  intro y hy X hn
  funext φ
  exact by_contra fun h => hn (unit_contains h (residue_mem_project _ hy))

lemma join_carries (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (B : Finset Blk) (w : Sequence) :
    Carries (joinSeed A g m n B w a) B := by
  intro y hy X hn
  funext φ
  exact by_contra fun h => hn (join_contains h (residue_mem_project _ hy))

omit [NeZero a] in
lemma support_at {u : Activities a} (hu : Supported u) (φ : Sm) :
    ∀ Y, atField u φ Y ≠ 0 → Conn Adj Y :=
  fun Y hy => by_contra fun h => hy (congrFun (hu Y h) φ)

variable (room : Room A) (ha : 29 ≤ a) (hc : A.Critical g m) (n : ℕ) (hb : IsPoly P.L 0 B)
include room ha hc hb

theorem unit_norm :
    NormBound A P.κ (unitSeed A g m n B a) (unitPrice ((P.L:ℝ)^5) (1/54) B.card) := by
  let k := bulkCost a A g m n
  obtain ⟨hk,ht⟩ := torusK_uniform room hc n ha
  have hl : 1 ≤ (P.L:ℝ)^5 := one_le_pow₀ P.L1.le
  have hr := ht.weaken (zero_le_one.trans hl)
    ((le_mul_of_one_le_left (zero_le_one.trans hl) one_le_two).trans room.weight)
  refine seed_norm (unit_local_seed A g m n B) ?_
    (k := unitCap k (project a B)) ⟨unitCap_nonneg hr.nonneg _,fun x => ?_⟩
    (unit_jet (siteLine hc room.small n) P.κp.le hr.nonneg (fun X => (hk X).1) _)
  · intro X hX
    funext φ
    exact by_contra fun h => hX (unit_conn (fun _ _ => adj_symm) (projected_conn P.odd.pos hb)
      (support_at (torusK_supported A g m n) φ) h)
  exact (unit_total hl hr (by norm_num) _ _).trans (price_mono hl (by norm_num) card_image_le)

theorem join_norm {b : ℝ} {x : Site a} (hw : NormBound A P.κ (w a) b) (hx : At x (w a)) :
    NormBound A P.κ (joinSeed A g m n B w a) (b * unitPrice ((P.L:ℝ)^5) (1/54) B.card) := by
  let k := bulkCost a A g m n
  obtain ⟨hk,ht⟩ := torusK_uniform room hc n ha
  obtain ⟨hm,hs,u,_,hu,hj⟩ := hw
  have hl : 1 ≤ (P.L:ℝ)^5 := one_le_pow₀ P.L1.le
  have hr := ht.weaken (zero_le_one.trans hl)
    ((le_mul_of_one_le_left (zero_le_one.trans hl) one_le_two).trans room.weight)
  refine seed_norm (join_local_seed hm A g m n B) ?_
    (k := joinCap k u x (project a B)) ⟨joinCap_nonneg hr.nonneg hu.nonneg _,fun i => ?_⟩
    (join_jet (siteLine hc room.small n) P.κp.le hr.nonneg (fun X => (hk X).1)
      hu.nonneg hj hx _)
  · intro X hX
    funext φ
    exact by_contra fun h => hX (join_conn (fun _ _ => adj_symm) (projected_conn P.odd.pos hb)
      (support_at (torusK_supported A g m n) φ) (support_at hs φ) h)
  have h₀ : 0 ≤ b := (sum_nonneg fun Y _ => mul_nonneg (by positivity) (hu.nonneg Y)).trans (hu.bound x)
  exact (join_total hl hr (by norm_num) hu _ _ _).trans
    (mul_le_mul_of_nonneg_left (price_mono hl (by norm_num) card_image_le) h₀)

end
end ConformalPhi4.Volume
