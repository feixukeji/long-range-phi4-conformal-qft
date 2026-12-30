import ConformalPhi4.Volume.SeedRead
import ConformalPhi4.Volume.SeedBounds

/-! Agreement of the unit and contact seed with their ordinary formulas. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {a : ℕ} [NeZero a] {B : Finset Blk} {w : Sequence}
open Polymer Extraction Ins Cluster
local instance (priority := high) seedBoundEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {k : Data A} {X : Finset Blk} {φ : Sm} {r : ℕ}

omit [NeZero P.L] in
lemma lift_site (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (hp : φ ∈ periodicSet a)
    (x : Blk) : plainV A g m n φ x = siteWeight a A g m n φ (residue a x) := by
  unfold plainV evalData Limit.potentialAt siteWeight
  rw [← quartic_eq,← massTerm_eq,← wick_eq A]
  exact (bare_potential A.S.rg.hσ (NeZero.pos a) hp _ _ _ x).symm

omit [NeZero P.L] in
lemma window_repr (ha : 2*r+2 ≤ a) :
    ∃ p : Site a → Blk, Function.Injective p ∧
      (∀ Y ⊆ window r, (project a Y).image p = Y) ∧
      (∀ i, residue a (p i) = i) ∧ Lift (chart a r) (Blk.pos ∘ p) ∧
      (∀ i, (p i).lev = 0) := by
  let f := extend (chart a r) (unchart a r)
  let p := block 0 ∘ f
  obtain ⟨hf,he⟩ := (chart_lift ha).extend
  have hi : Function.Injective p := by
    intro i j hij
    rw [← he i,← he j]
    exact congrArg _ (congrArg Blk.pos hij)
  refine ⟨p,hi,?_,he,hf,fun _ => rfl⟩
  intro Y hy
  refine Eq.trans (image_congr ?_) (chart_section ha hy)
  intro i hi
  exact congrArg (block 0) (if_pos (chart_contains _ hy hi))

set_option maxHeartbeats 500000 in
theorem seed_lift (hc : A.Critical g m) (n : ℕ) (hb : Level B) (hw : Agrees A w k) (hx : Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ ∈ periodicSet (a:ℝ),
      unitSeed A g m n B a (project a X) φ = evalData A (Limit.unitMark A g m n B) X φ ∧
      joinSeed A g m n B w a (project a X) φ = evalData A (Limit.contact A g m n B k) X φ := by
  obtain ⟨r,hx',hb'⟩ := ((window_eventually hx).and (window_eventually hb)).exists
  have hu : ∀ᶠ a : ℕ in atTop, ∀ Y ∈ X.powerset, ∀ [NeZero a], ∀ φ ∈ periodicSet (a:ℝ),
      w a (project a Y) φ = evalData A k Y φ :=
    (eventually_all_finset _).mpr fun Y hY => hw Y (fun x h => hx x (mem_powerset.mp hY h))
  filter_upwards [hu,eventually_ge_atTop 29,eventually_ge_atTop (2*r+2)] with a hW ha hs _ φ hp
  rw [read_unit,read_join]
  obtain ⟨p,hi,he,hp',hl,hlev⟩ := window_repr hs
  have hn := he X hx'
  have hm := he B hb'
  by_cases hB : project a B ⊆ project a X
  swap
  · have hnb : ¬ B ⊆ X := fun h => hB (projection_subset a h)
    exact ⟨(show unitSeed A g m n B a (project a X) φ = 0 from
      by_contra fun h => hB (unit_contains h)).trans
      (by_contra fun h => hnb (unit_contains (Ne.symm h))),
      (show joinSeed A g m n B w a (project a X) φ = 0 from
      by_contra fun h => hB (join_contains h)).trans
      (by_contra fun h => hnb (join_contains (Ne.symm h)))⟩
  have hsub := chart_contains a hx'
  have hv (i) (_ : i ∈ project a X) : plainV A g m n φ (p i) = siteWeight a A g m n φ i := by
    rw [lift_site A g m n hp,hp']
  have ht (i) (hi : i ∈ project a X) (j) (hj : j ∈ project a X) :
      Tch P.L (p i) (p j) ↔ Adj i j :=
    (same_touch P.odd.pos (hlev _) (hlev _)).trans (hl.adj_iff (hsub hi) (hsub hj)).symm
  have hk (Y) (hy : Y ⊆ project a X) : plainData A (A.bulkInput g m n) φ (Y.image p) =
      atField (torusK A g m n a) φ Y := by
    rw [atField,torusK_eq hc n ha (hl.mono (hy.trans hsub)) hp,
      show block 0 ∘ (Blk.pos ∘ p) = p from funext fun i => Blk.ext (hlev i).symm rfl]
    rfl
  have hw' (Y) (hy : Y ⊆ project a X) : plainData A k φ (Y.image p) = atField (w a) φ Y := by
    have hh : Y.image p ⊆ X := hn ▸ image_mono p hy
    have hq := hW _ (mem_powerset.mpr hh) φ hp
    rw [project_section hp'] at hq
    exact hq.symm
  have h₁ := unit_image hi ht hB hv hk
  have h₂ := join_image hi ht hB hv hk hw'
  rw [hn,hm] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩

theorem unit_agrees (hc : A.Critical g m) (n : ℕ) (hb : Level B) :
    Agrees A (unitSeed A g m n B) (Limit.unitMark A g m n B) := by
  intro X hx
  have hw : Agrees A (fun _ _ => 0) 0 :=
    fun _ _ => Eventually.of_forall fun _ _ _ _ => rfl
  filter_upwards [seed_lift hc n hb hw hx] with _ h _ _ hp using (h _ hp).1

theorem join_agrees (hc : A.Critical g m) (n : ℕ) (hb : Level B) (hw : Agrees A w k) :
    Agrees A (joinSeed A g m n B w) (Limit.contact A g m n B k) := by
  intro X hx
  filter_upwards [seed_lift hc n hb hw hx] with _ h _ _ hp using (h _ hp).2

end
end ConformalPhi4.Volume
