import ConformalPhi4.Volume.TerminalLimit
import ConformalPhi4.Volume.MarkTail

/-! A finite-sum limit criterion for varying quotient index sets. Small
supports come from a fixed finite set, and the uniform bound has one
spare power of two for every block. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Classical

variable {α : Type} {β : ℕ → Type} [∀ q, Fintype (β q)]

theorem tight_sum (V : α → Prop) (p : ∀ q, α → β q) (d : ∀ q, β q → ℕ)
    (F : ∀ q, β q → ℂ) (f : α → ℂ) {C : ℝ}
    (hin : ∀ S : Finset α, (∀ x ∈ S, V x) → ∀ᶠ q in atTop, Set.InjOn (p q) S)
    (hpt : ∀ x, V x → Tendsto (fun q => F q (p q x)) atTop (𝓝 (f x)))
    (h0 : ∀ x, ¬ V x → f x = 0)
    (hB : ∀ᶠ q in atTop, ∑ y, 2^(d q y) * ‖F q y‖ ≤ C)
    (ht : ∀ n, ∃ S : Finset α, (∀ x ∈ S, V x) ∧
      ∀ᶠ q in atTop, ∀ y, F q y ≠ 0 → d q y < n → y ∈ S.image (p q)) :
    Summable f ∧ Tendsto (fun q => ∑ y, F q y) atTop (𝓝 (∑' x, f x)) := by
  have h₁ (S : Finset α) (hs : ∀ x ∈ S, V x) :
      (∑ x ∈ S, ‖f x‖) ≤ C := by
    refine le_of_tendsto (tendsto_finsetSum S (fun x hx => (hpt x (hs x hx)).norm)) ?_
    filter_upwards [hB,hin S hs] with q hq hi
    rw [← sum_image (f := fun y => ‖F q y‖) hi]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _))
      ((sum_le_sum fun y _ => le_mul_of_one_le_left (norm_nonneg _)
        (one_le_pow₀ (one_le_two (α := ℝ)))).trans hq)
  have he (S : Finset α) : ∑ x ∈ S, ‖f x‖ ≤ C := by
    rw [← sum_filter_of_ne (p := V) (fun x _ hx => by_contra fun hn => hx (by rw [h0 x hn,norm_zero]))]
    exact h₁ _ (fun _ hx => (mem_filter.mp hx).2)
  have hsum := (summable_of_sum_le (fun _ => norm_nonneg _) he).of_norm
  refine ⟨hsum,Metric.tendsto_nhds.mpr fun e he => ?_⟩
  have hl : Tendsto (fun n : ℕ => C / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have he' : 0 < e/3 := by positivity
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he')).exists
  obtain ⟨S,hS,hsmall⟩ := ht n
  obtain ⟨T,hT,hnear⟩ := ((eventually_ge_atTop S).and
    (Metric.tendsto_nhds.mp hsum.hasSum _ he')).exists
  let U := T.filter V
  have hu : ∀ x ∈ U, V x := fun _ hx => (mem_filter.mp hx).2
  have hs : S ⊆ U := fun x hx => mem_filter.mpr ⟨hT hx,hS x hx⟩
  have heq : ∑ x ∈ U, f x = ∑ x ∈ T, f x :=
    sum_subset (filter_subset _ _) fun x hx h => h0 x (fun hv => h (mem_filter.mpr ⟨hx,hv⟩))
  have hlim := tendsto_finsetSum U (fun x hx => hpt x (hu x hx))
  filter_upwards [hB,hin U hu,hsmall,Metric.tendsto_nhds.mp hlim _ he'] with q hq hi ht' hq'
  have hbound : dist (∑ y, F q y) (∑ x ∈ U, F q (p q x)) ≤ C / 2^n := by
    rw [← sum_image (f := F q) hi,dist_eq_norm,← sum_sdiff_eq_sub (subset_univ _)]
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun y _ _ => mul_nonneg (by positivity) (norm_nonneg _))).trans hq)
    intro y hy
    by_cases hz : F q y = 0
    · simp [hz]
    have hd : n ≤ d q y := le_of_not_gt fun h =>
      (mem_sdiff.mp hy).2 (image_subset_image hs (ht' y hz h))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd) (norm_nonneg _)
  rw [heq] at hq'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hbound.trans_lt hn)
    ((dist_triangle _ _ _).trans_lt (add_lt_add hq' hnear))).trans_eq (by ring))

end
end ConformalPhi4.Volume
