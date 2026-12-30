import ConformalPhi4.Point.Partitions

/-! 有限环面任意多个标记的单壳层精确公式。背景是同一个裸势
和同一组抽取系数，每个合并项都包含所有相关父块。 -/
open Finset MeasureTheory
namespace ConformalPhi4.Point.Labels
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Reblock Ins Classical Volume
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {ι : Type} [DecidableEq ι] {s : Finset ι}
  {a L : ℕ} [NeZero a] [NeZero L] {R : Type} [CommRing R]

lemma no_overlap (v : Site a → R) (K : Pol a R) {p q : Pol a R}
    {x y : Site a} (hp : At x p) (hq : At y q) (hxy : Adj x y) :
    Z v (K+q+p) - Z v (K+q) = Z v (K+p) - Z v K := by
  have h := insert_add adj_refl (fun _ _ => adj_symm) univ v K p hq
  rw [pair_touch _ _ _ hq hp hxy,add_zero] at h
  rw [Z,Z,Z,Z,gas_add adj_refl (fun _ _ => adj_symm) _ _ _ hp,add_sub_cancel_left,
    gas_add adj_refl (fun _ _ => adj_symm) _ _ _ hp,add_sub_cancel_left,h]

local notation "W" => (Sm → ℂ)

lemma multi_at (d : Slice a L) (γ : Measure Sm) (K : Pol (a*L) W)
    (w : ι → Pol (a*L) W) {i : ι} (hi : i ∈ s) {x : Site (a*L)} (hw : At x (w i)) :
    At (parent a L x) (Labels.mixed (d.output γ) K w s) := by
  rw [← insert_erase hi,mixed_insert _ _ _ (notMem_erase _ _)]
  intro X hx
  rw [coeff,Finset.sum_apply]
  exact sum_eq_zero fun t _ => by
    rw [Pi.smul_apply,show (d.output γ (corners K w t + w i) - d.output γ (corners K w t)) X =
      0 from d.linear_at γ _ hw X hx,smul_zero]

theorem regroup_output (d : Slice a L) (γ : Measure Sm) (K : Pol (a*L) W)
    (w : ι → Pol (a*L) W) (h : ∀ i ∈ s, ∃ x, At x (w i)) :
    Labels.mixed (Z d.coarse ∘ d.output γ) K w s =
      Labels.mixed (Z d.coarse) (d.output γ K) (fun i => d.linear γ K (w i)) s +
        ∑ Q ∈ (parts s).erase (singles s),
          Labels.mixed (Z d.coarse) (d.output γ K) (Labels.mixed (d.output γ) K w) Q := by
  refine partition_step _ _ _ _ ?_
  intro t ht u _ i hi hi' Y
  obtain ⟨x,hx⟩ := h i (ht hi)
  exact no_overlap _ _ (multi_at d γ K w hi hx) (multi_at d γ K w hi' hx) (adj_refl _)

lemma mixed_integral {γ : Measure Sm} (f : Finset ι → Sm → ℂ)
    (hi : ∀ t ⊆ s, Integrable (f t) γ) :
    Integrable (coeff f s) γ ∧ (∫ ζ, coeff f s ζ ∂γ) = coeff (fun t => ∫ ζ, f t ζ ∂γ) s := by
  have h (t) (ht : t ∈ s.powerset) : Integrable (fun ζ => ((-1:ℤ)^(s \ t).card) • f t ζ) γ :=
    (hi t (mem_powerset.mp ht)).smul _
  rw [coeff,coeff]
  refine ⟨integrable_finsetSum' _ h,?_⟩
  simp only [Finset.sum_apply,Pi.smul_apply]
  rw [integral_finsetSum _ h]
  refine sum_congr rfl fun t _ => ?_
  simp only [zsmul_eq_mul,integral_const_mul]

theorem step_many (d : Slice a L) {γ : Measure Sm} {D : DCutoff} {Δ : ℝ}
    (ha : 3 ≤ a) (hL : 1 < L) (law : ShellLaw D Δ a L γ)
    (hp : ∀ i : Site (a*L), d.p i ∈ localRing L {parent a L i})
    (K : Pol (a*L) W) (w : ι → Pol (a*L) W) (h : ∀ i ∈ s, ∃ x, At x (w i))
    (ok : ∀ t ⊆ s, d.Admissible γ (corners K w t)) :
    Integrable (Labels.mixed (Z d.fine) K w s) γ ∧
    (∫ ζ, Labels.mixed (Z d.fine) K w s ζ ∂γ) = d.total *
      (Labels.mixed (Z d.coarse) (d.output γ K) (fun i => d.linear γ K (w i)) s +
        ∑ Q ∈ (parts s).erase (singles s),
          Labels.mixed (Z d.coarse) (d.output γ K) (Labels.mixed (d.output γ) K w) Q) := by
  obtain ⟨hh,he⟩ := mixed_integral (s := s) (γ := γ) (fun t => Z d.fine (corners K w t))
    (fun t ht => (ok t ht).integral ha hL law)
  refine ⟨hh,he.trans ?_⟩
  rw [← regroup_output d γ K w h,Labels.mixed,coeff,coeff,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [Slice.step ha hL law hp (ok _ (mem_powerset.mp ht)),Function.comp_apply,mul_smul_comm]

end
end ConformalPhi4.Point.Labels
