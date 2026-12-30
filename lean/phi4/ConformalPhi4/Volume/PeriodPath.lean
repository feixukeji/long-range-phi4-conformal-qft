import ConformalPhi4.Volume.SeedLift
import ConformalPhi4.WardWeightedActivity

/-! Periodization of a smooth compact shift and exact agreement in each
fixed patch. Local observables see equality of the fields on their blocks. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] {X B : Finset Blk} {φ ψ H : Sm} {k : Data A}
open scoped ContDiff

def CompactPath (H : Sm) := HasCompactSupport (H : E3 → ℝ)

def wrap (a : ℕ) [NeZero a] {H : Sm} (hH : CompactPath H) : Sm :=
  ⟨images a (H : E3 → ℝ),images_smooth (by exact_mod_cast NeZero.pos a) H hH⟩

theorem wrap_periodic (hH : CompactPath H) : wrap a hH ∈ periodicSet a :=
  fun x z => images_periodic _ _ x.ofLp z

omit [NeZero a] in
lemma wrap_range (hH : CompactPath H) (b : ℝ) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ x : E3, ‖x‖ ≤ b →
      (wrap a hH : E3 → ℝ) x = (H : E3 → ℝ) x := by
  obtain ⟨c,hc⟩ := (Metric.isBounded_iff_subset_closedBall (0:E3)).mp hH.isCompact.isBounded
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c+b))]
    with a ha _ x hx
  change (∑' z : Grid, (H:E3 → ℝ) (x+move a z)) = _
  rw [tsum_eq_single (0 : Grid)]
  · have hz : move a 0 = 0 := by ext i; change (a:ℝ) * ((0:Grid) i:ℝ) = 0; simp
    rw [hz,add_zero]
  intro z hz
  by_contra hn
  have hm : ‖x+move a z‖ ≤ c := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using
      hc (subset_tsupport (H:E3 → ℝ) (show x+move a z ∈ Function.support (H:E3 → ℝ) from hn))
  have ht : ‖move a z‖ < a := by
    have h := norm_sub_le (x+move a z) x
    rw [add_sub_cancel_left] at h; linarith
  apply hz
  funext i
  have hu : |(a:ℝ)*(z i:ℝ)| < a := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (move a z) i).trans_lt ht
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_lt_iff_lt_one_right
    (by exact_mod_cast NeZero.pos a : (0:ℝ) < a)] at hu
  have hv : |z i| < 1 := by exact_mod_cast hu
  rw [abs_lt] at hv; exact show z i = 0 by omega

omit [NeZero a] in
lemma wrap_blocks (hH : CompactPath H) (X : Finset Blk) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ l ∈ X, ∀ x ∈ cb l,
      (wrap a hH : E3 → ℝ) x = (H:E3 → ℝ) x := by
  have ht : ∀ᶠ a : ℕ in atTop, ∀ l ∈ X, ∀ [NeZero a], ∀ x ∈ cb l,
      (wrap a hH : E3 → ℝ) x = (H:E3 → ℝ) x := by
    refine (eventually_all_finset _).mpr fun l _ => ?_
    obtain ⟨b,hb⟩ := (Metric.isBounded_iff_subset_closedBall (0:E3)).mp
      (cube_compact l.pos).isBounded
    filter_upwards [wrap_range hH b] with a h _ x hx using h x
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hb (cb_sub_cube hx))
  filter_upwards [ht] with _ hh _ l hl using hh l hl

omit [NeZero a] in
lemma onBlocks_congr {E : Type} [MeasurableSpace E] [Nonempty E] [StandardBorelSpace E] {F : Sm → E}
    (hm : ∀ (β : Type) [MeasurableSpace β] (u : β → Sm), OnBlocks X u →
      Measurable (fun t => F (u t)))
    (he : ∀ l ∈ X, ∀ x ∈ cb l, (φ:E3 → ℝ) x = (ψ:E3 → ℝ) x) : F φ = F ψ := by
  let S : Set E3 := {x | ∃ l ∈ X, x ∈ cb l}
  let p : Sm → S → ℝ := fun u x => (u:E3 → ℝ) x
  have h : Measurable[MeasurableSpace.comap p inferInstance] F := by
    let : MeasurableSpace Sm := MeasurableSpace.comap p inferInstance
    have hp : Measurable p := Measurable.of_comap_le le_rfl
    exact hm Sm id (fun l hl x hx => (measurable_pi_apply (⟨x,l,hl,hx⟩ : S)).comp hp)
  obtain ⟨f,_,hf⟩ := h.exists_eq_measurable_comp
  rw [hf,Function.comp_apply,Function.comp_apply]
  exact congrArg f (funext fun x => by obtain ⟨l,hl,hx⟩ := x.property; exact he _ hl _ hx)

omit [NeZero a] in
theorem Readable.eq (hr : Readable A k)
    (he : ∀ l ∈ X, ∀ x ∈ cb l, (φ:E3 → ℝ) x = (ψ:E3 → ℝ) x) :
    evalData A k X φ = evalData A k X ψ :=
  onBlocks_congr (fun β _ u => hr β u X) he

omit [NeZero a] in
lemma Readable.translated (hr : Readable A k) (H : Sm) : Readable A (Limit.move A H k) := by
  intro β _ u X hu
  have hv : OnBlocks X (fun t => u t + H) :=
    fun _ hl _ hx => (hu _ hl _ hx).add measurable_const
  simpa only [evalData,Limit.move,map_add] using hr β _ _ hv

omit [NeZero a] in
lemma G_congr (x : Blk) (κ : ℝ) (he : ∀ y ∈ cb x, (φ:E3 → ℝ) y = (ψ:E3 → ℝ) y) :
    G 6 κ φ x = G 6 κ ψ x :=
  onBlocks_congr (X := {x}) (F := fun u => G 6 κ u x)
    (fun _ _ _ hu => (hu.read (mem_singleton_self _)).G _ _)
    (fun _ hl => (mem_singleton.mp hl).symm ▸ he)

end
end ConformalPhi4.Volume
