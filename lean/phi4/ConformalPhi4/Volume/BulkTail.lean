import ConformalPhi4.Volume.BulkBounds
import ConformalPhi4.Volume.Tail

/-! Exponential tails of the actual bulk, including the zero-field jet. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

local instance (priority := high) tailEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]

lemma RootBound.long {B C b : ℝ} (hb : 0 ≤ b) (hB : 2*b ≤ B) {k : Pol a ℝ}
    (hk : RootBound B k C) (s : Finset (Finset (Site a))) (hs : ∀ X ∈ s, a ≤ X.card) :
    ∑ X ∈ s, b^X.card * k X ≤ (a:ℝ)^3 / 2^a * C := by
  have hB' := (mul_nonneg zero_le_two hb).trans hB
  refine long_bound s _ hs (fun _ _ => mul_nonneg (pow_nonneg hb _) (hk.nonneg _)) ?_
  intro x
  refine le_trans ?_ (hk.bound x)
  have hs' : s.filter (fun X => x ∈ X) ⊆ univ.powerset.filter (fun X => x ∈ X) :=
    filter_subset_filter _ (fun _ _ => mem_powerset.mpr (subset_univ _))
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (by convert! hs' using 1; congr!)
    (fun _ _ _ => mul_nonneg (pow_nonneg hB' _) (hk.nonneg _)))
  intro X _
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg zero_le_two hb) hB _) (hk.nonneg X)

theorem bulk_tail (room : Room A) (hc : A.Critical g m) (n : ℕ) (ha : 29 ≤ a)
    (s : Finset (Finset (Site a))) (hs : ∀ X ∈ s, a ≤ X.card) :
    (∑ X ∈ s, ((P.L:ℝ)^5)^X.card * bulkCost a A g m n X) ≤
        (a:ℝ)^3 / 2^a * (1/54) ∧
    (∑ X ∈ s, ((P.L:ℝ)^5)^X.card * starCost a A g m n X) ≤
        (a:ℝ)^3 / 2^a * (1/54) := by
  obtain ⟨hk,hb⟩ := torusK_uniform room hc n ha
  have ht := hb.long (by positivity) room.weight s hs
  refine ⟨ht,(sum_le_sum fun X _ => ?_).trans ht⟩
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hk X).2
    (zeroCost_le room.radii X _ _)) (by positivity)

def longSets (a : ℕ) [NeZero a] :=
  (univ : Finset (Finset (Site a))).filter (fun X => a ≤ X.card)

def windingSets (a : ℕ) [NeZero a] :=
  (univ : Finset (Finset (Site a))).filter Winding

theorem bulk_tail_limit (room : Room A) (hc : A.Critical g m) (n : ℕ)
    (s : ∀ q : ℕ, Finset (Finset (Site (q+3)))) (hs : ∀ q, ∀ X ∈ s q, q+3 ≤ X.card) :
    Tendsto (fun q => ∑ X ∈ s q, ((P.L:ℝ)^5)^X.card * bulkCost (q+3) A g m n X)
      atTop (𝓝 0) ∧
    Tendsto (fun q => ∑ X ∈ s q, ((P.L:ℝ)^5)^X.card * starCost (q+3) A g m n X)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun q : ℕ => q+3) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun q => Nat.le_add_right q 3) tendsto_id
  have hu := ((tendsto_pow_const_div_const_pow_of_one_lt 3 (one_lt_two : (1:ℝ) < 2)).comp ht).mul_const
    ((1:ℝ)/54)
  rw [zero_mul] at hu
  have hl := ht.eventually (eventually_ge_atTop 29)
  exact ⟨squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) ENNReal.toReal_nonneg) (hl.mono fun q hq =>
      (bulk_tail room hc n hq (s q) (hs q)).1) hu,
    squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) ENNReal.toReal_nonneg) (hl.mono fun q hq =>
      (bulk_tail room hc n hq (s q) (hs q)).2) hu⟩

theorem bulk_winding_limit (room : Room A) (hc : A.Critical g m) (n : ℕ) :
    Tendsto (fun q : ℕ => ∑ X ∈ windingSets (q+3),
      ((P.L:ℝ)^5)^X.card * bulkCost (q+3) A g m n X) atTop (𝓝 0) ∧
    Tendsto (fun q : ℕ => ∑ X ∈ windingSets (q+3),
      ((P.L:ℝ)^5)^X.card * starCost (q+3) A g m n X) atTop (𝓝 0) :=
  bulk_tail_limit room hc n (fun q => windingSets (q+3))
    (fun _ _ hx => winding_size (mem_filter.mp hx).2)

theorem bulk_bounds_family (h : Boosted P 27) (D : DCutoff) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m →
    ∀ n a : ℕ, ∀ [NeZero a], 29 ≤ a →
      RootBound ((P.L:ℝ)^5) (bulkCost a A g m n) (C * ε^(1/2:ℝ)) ∧
      RootBound ((P.L:ℝ)^5) (starCost a A g m n) (C * ε^2) := by
  refine ⟨bulkConstant P,?_,?_⟩
  · have := P.Cp; have := P.Ap; unfold bulkConstant coeff; positivity
  filter_upwards [room_eventually h D] with ε hr A g m hc n a _ ha
  exact torusK_bounds (hr A) hc n ha

end
end ConformalPhi4.Volume
