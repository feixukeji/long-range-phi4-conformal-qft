import ConformalPhi4.Point.PinnedGas
import ConformalPhi4.Point.TerminalBill

/-! 固定深度，逐个连通簇把真实裸观测量转为有限环面标记。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical Polymer Extraction Ins Point.Labels
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {q k : ℕ}
  {X : Finset Blk} {y : Blk} {w : Family A}

structure PinnedAt (A : D.Dynamics P ε) (y : Blk) (X : Finset Blk) (w : Family A) : Prop where
  inside : y ∈ X
  legal : IsPoly P.L 0 X
  input : Input A P.κ {y} w
  off : ∀ Y, Y ≠ X → ∀ φ, values w Y φ = 0

omit [NeZero a] in
lemma PinnedAt.off_site (h : PinnedAt A y X w) (a : ℕ) {Y : Finset (Site a)}
    (hy : Y ≠ project a X) (φ : Sm) :
    initialMark a A (values w) y Y φ = 0 := by
  unfold initialMark
  split
  · rename_i ht
    exact h.off _ (fun he => hy ((ht.2.2.choose_spec.1.project_blocks 0).symm.trans
      (congrArg (project a) he))) _
  rfl

lemma PinnedAt.value (h : PinnedAt A y X w)
    (hc : (project a X).card = X.card) (g m : ℝ) {φ : Sm} (hp : φ ∈ periodicSet a)
    (he : initialMark a A (values w) y (project a X) φ = evalData A (values w) X φ) :
    initialMark a A (values w) y (project a X) φ = Limit.observable A g m X (values w) φ *
      ∏ i ∈ project a X, siteWeight a A g m 0 φ i := by
  have hv := h.legal.2
  have hv' : (∏ i ∈ project a X, siteWeight a A g m 0 φ i) =
      Complex.exp (-evalData A (Limit.potentialAt A g m 0) X φ) := by
    rw [project,prod_image (card_image_iff.mp hc),potential_split A g m 0 hv,
      ← sum_neg_distrib,Complex.exp_sum]
    exact prod_congr rfl fun i _ => (lift_site A g m 0 hp i).symm
  rw [hv',he,Limit.observable,sum_eq_single_of_mem X (mem_powerset.mpr subset_rfl)]
  · change _ = evalData A (values w) X φ * Complex.exp _ * _
    erw [mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  exact fun Y _ hn => mul_eq_zero_of_left (h.off Y hn _) _

variable [NeZero P.L] {b : ι → Blk} {V : ι → Finset Blk} {u : ι → Family A}

def starts (A : D.Dynamics P ε) (b : ι → Blk) (u : ι → Family A) (a : ℕ) :=
  fun i => initialMark a A (values (u i)) (b i)

variable (hu : ∀ i ∈ s, PinnedAt A (b i) (V i) (u i))
   (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (Tch P.L) (V i) (V j))

omit [NeZero P.L] in
include hu in
lemma starts_usable (a : ℕ) [NeZero a] : Usable (2*P.κ) (starts A b u a) s := by
  intro i hi
  exact ⟨(initialMark_norm a (hu _ hi).input (mem_singleton_self _)).double.controlled,
    _,initialMark_at a A (values (u i)) (b i)⟩

include hu ha in
theorem densityMany_bare (g m : ℝ) :
    ∀ᶠ q in atTop, ∀ φ ∈ periodicSet (↑(q+3:ℕ):ℝ),
      densityMany (q+3) A g m 0 (starts A b u (q+3)) s φ =
        (∏ i ∈ s, Limit.observable A g m (V i) (values (u i)) φ) * bulkF A g m 0 (q+3) φ := by
  have hl (i) (hi : i ∈ s) : Level (V i) := (hu i hi).legal.2
  have h₁ (i) (hi : i ∈ s) : Agrees A (fun a _ => initialMark a A (values (u i)) (b i))
      (values (u i)) := by
    refine agrees_anchor ((hl i hi) _ (hu i hi).inside) ?_
    filter_upwards [eventually_ge_atTop 3] with a h _ using
      initialMark_eq h (hu i hi).input (mem_singleton_self _)
  have h₂ := tendsto_atTop_mono (fun x => Nat.le_add_right x 3) tendsto_id
  have h₃ := (eventually_all_finset s).mpr fun i hi =>
    ((h₂.eventually (h₁ i hi _ (hl i hi))).and (card_stable (hl i hi))).and
      ((eventually_all_finset s).mpr fun j hj => project_apart P.odd.pos (hl i hi) (hl j hj))
  filter_upwards [h₃] with q hq φ hp
  have h₀ : atField (torusK A g m 0 (q+3)) φ = 0 := by rw [torusK_zero]; rfl
  rw [densityMany,bulkF,density₀,h₀]
  refine pinned adj_refl (fun _ _ => adj_symm) _ _ _ (fun i => project (q+3) (V i)) _ ?_ ?_
  · intro i hi
    have ht := hu i hi
    exact ⟨⟨_,residue_mem_project _ ht.inside⟩,subset_univ _,fun _ h => ht.off_site _ h _,
      ht.value (hq i hi).1.2 g m hp ((hq i hi).1.1 φ hp)⟩
  intro i hi j hj hn
  exact ((hq i hi).2 j hj).mpr (ha i hi j hj hn)

end
end ConformalPhi4.Volume
