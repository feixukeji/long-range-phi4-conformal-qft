import ConformalPhi4.WardHoleRatio

/-! Unit collection in the complement of one fixed polymer, first in
finite boxes and then at the terminal value of the autonomous layer. -/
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
namespace EndPoint
open Volume Polymer Cluster Ins Extraction Reblock Step
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable {B₀ : Finset Blk}

lemma unit_at (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (B₀ : Finset Blk) (hx : X ⊆ Λ) :
    unitMark A g m k B₀ X 0 = unitA (Tch P.L) Λ
      (fun l => Complex.exp (-potentialAt A g m k {l} 0))
      (fun Y => A.bulkInput g m k Y 0) B₀ X := by
  rw [unitMark,unitA_split,unitA_split,← BMS.Unit.families_eq hx,
    ← BMS.Unit.families_eq (Subset.refl X)]
  have hv (l) (hl : l ∈ X) : BMS.Unit.eval (potentialAt A g m k) (0 : BMS.Field _ _ X) {l} =
      potentialAt A g m k {l} 0 := by rw [BMS.Unit.eval,dif_pos (singleton_subset_iff.mpr hl),map_zero]
  congr 1
  · split_ifs with he
    · subst B₀
      exact prod_congr rfl fun l hl => by rw [hv _ hl]
    · rfl
  refine sum_congr rfl fun V hV => ?_
  obtain ⟨hh,he,_⟩ := BMS.Unit.info hV
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun W hw => ?_)
  · rw [hv _ (he ▸ mem_union_left _ (mem_sdiff.mp hi).1)]
  · rw [BMS.Unit.eval,dif_pos (mem_polys.mp (hh W hw).1).1,map_zero]

lemma unit_reaches (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ)
    (h : unitMark A g m k B₀ X 0 ≠ 0) : B₀ ⊆ X := by
  unfold unitMark unitA at h
  obtain ⟨V,hV,_⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (mem_filter.mp hV).2 ▸ subset_union_left

lemma box_unit (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ)
    (hb : B₀ ⊆ blocks r) (hap : Apart (Tch P.L) Y B₀) :
    (∑ X ∈ (blocks r).powerset.filter (Apart (Tch P.L) Y),
      unitMark A g m k B₀ X 0 * boxRatio A g m k (Y ∪ X) r 0) =
      boxRatio A g m k Y r 0 := by
  let v (l : Blk) := Complex.exp (-potentialAt A g m k {l} 0)
  let K (X : Finset Blk) := A.bulkInput g m k X 0
  have h := unit_hole (tch_refl P.odd.pos) (fun _ _ => tch_symm) hb hap v K
  simp only [boxRatio,map_zero,← mul_div_assoc,← Finset.sum_div]
  refine congrArg (· / _) (Eq.trans ?_ h.symm)
  exact sum_congr rfl fun X hx => congrArg (· * _) (unit_at A g m k B₀ (mem_powerset.mp
    (mem_filter.mp hx).1))

def separatedWeight (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (Y X : Finset Blk) :=
  if Apart (Tch P.L) Y X then hole A g m k (Y ∪ X) else 0

lemma level_union (hy : Level Y) (hx : Level X) : Level (Y ∪ X) :=
  fun l h => (mem_union.mp h).elim (hy l) (hx l)

include H hε hl in
theorem unit_point (k : ℕ) (hb : Level B₀) (hx : x.lev = 0) {u : A.V x}
    (hu : u.val = unitMark A g m k B₀) (hy : Level Y) :
    (∑' X, u.val X 0 * separatedWeight A g m k Y X) =
      if Apart (Tch P.L) Y B₀ then hole A g m k Y else 0 := by
  by_cases hap : Apart (Tch P.L) Y B₀
  swap
  · rw [if_neg hap]
    refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
    intro X
    by_contra hn
    obtain ⟨hu',h⟩ := mul_ne_zero_iff.mp hn
    rw [hu] at hu'
    have hs := unit_reaches _ _ _ _ hu'
    refine hap fun a ha b hb ht => h (if_neg fun h' => h' a ha b (hs hb) ht)
  rw [if_pos hap]
  let f (r : ℕ) X := if X ⊆ blocks r ∧ Apart (Tch P.L) Y X then
      u.val X 0 * boxRatio A g m k (Y ∪ X) r 0 else 0
  have hs := (weight_sum hx u zero_le_two (le_trans (by norm_num) (eight P))).1
  have ht : Tendsto (fun r => ∑' X, f r X) atTop
      (𝓝 (∑' X, u.val X 0 * separatedWeight A g m k Y X)) := by
    refine tendsto_tsum_of_dominated_convergence (hs.mul_left ((2:ℝ)^Y.card)) (fun X => ?_) ?_
    · by_cases h0 : u.val X 0 = 0
      · simp [f,h0]
      have hX := (anchored_zero u h0).1.2
      by_cases h : Apart (Tch P.L) Y X
      · rw [separatedWeight,if_pos h]
        refine ((hl k _ (level_union hy hX)).const_mul (u.val X 0)).congr' ?_
        filter_upwards [exhaustion hX] with r hr
        exact (if_pos ⟨hr,h⟩).symm
      · simp [f,separatedWeight,h]
    filter_upwards [exhaustion hy] with r hr X
    have hn := weight_nn zero_le_two u X
    unfold f
    split
    · rename_i h
      rw [norm_mul,weightAt,← mul_assoc,← pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_right ((box_bounds H hε k (union_subset hr h.1)).1.trans
        (pow_le_pow_right₀ one_le_two (card_union_le _ _))) (norm_nonneg _)
    · rw [norm_zero]; positivity
  have he : Tendsto (fun r => ∑' X, f r X) atTop (𝓝 (hole A g m k Y)) := by
    refine (hl k Y hy).congr' ?_
    filter_upwards [exhaustion hb] with r hr
    rw [← box_unit _ _ _ _ hr hap,tsum_eq_sum (s := (blocks r).powerset.filter (Apart (Tch P.L) Y))]
    · refine sum_congr rfl fun X hX => ?_
      simp only [mem_filter,mem_powerset] at hX
      unfold f; rw [if_pos hX,hu]
    · intro X hX
      simp only [mem_filter,mem_powerset] at hX
      exact if_neg hX
  exact tendsto_nhds_unique ht he

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
