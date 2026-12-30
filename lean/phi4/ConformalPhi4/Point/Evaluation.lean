import ConformalPhi4.Point.Pin

/-! 将逐个场上的有限线性恒等式传到共同体积聚点。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Point.Labels Dynamics Polymer Extraction Ins
set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i : ι} {y : Blk} {B : Finset Blk}
  {w : Sequence} {u : ι → Sequence}
  {α : Type} {t : Finset α}

def observed (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (s : Finset ι) (u : ι → Sequence) :=
  densityMany a A g m n (fun j => u j a) s

def pinned (A : D.Dynamics P ε) (g m : ℝ) (n l : ℕ)
    (i : ι) (s : Finset ι) (u : ι → Sequence) (w : Sequence) :=
  readMany A g m n l (insert i s) (Function.update u i w)

omit [NeZero P.L] in
lemma admissible_update (hu : ∀ j ∈ s, Admitted A (u j)) (hw : Admitted A w) :
    ∀ j ∈ insert i s, Admitted A (Function.update u i w j) := by
  intro j hj
  by_cases h : j = i
  · simpa [h] using hw
  rw [Function.update_of_ne h]
  exact hu j ((mem_insert.mp hj).resolve_left h)

omit [NeZero P.L] in
lemma Admitted.field (hw : Admitted A w) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ, ∃ x, At x (atField (w a) φ) := by
  filter_upwards [hw.choose_spec] with a ha _ φ
  obtain ⟨x,hx⟩ := ha.2
  exact ⟨x,fun X hn => by rw [atField,hx X hn]; rfl⟩

lemma observed_pin (g m : ℝ) (n : ℕ) (hi : i ∉ s) {a : ℕ} [NeZero a] {φ : Sm}
    (hw : ∃ x, At x (atField (w a) φ)) :
    observed a A g m n (insert i s) (Function.update u i w) φ =
      around Adj univ (siteWeight a A g m n φ) (atField (torusK A g m n a) φ)
        (fun j => atField (u j a) φ) s (atField (w a) φ) := by
  obtain ⟨x,hx⟩ := hw
  have ht : At x (atField (Function.update u i w i a) φ) := by rwa [Function.update_self]
  unfold observed densityMany Z
  rw [mixed_around adj_refl (fun _ _ => adj_symm) hi ht]
  dsimp only
  rw [Function.update_self]
  exact around_congr fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

variable (room : MarkRoom A) (rt : TerminalRoom A) (he : P.A*ε ≤ P.cL) (hc : A.Critical g m)
    (hu : ∀ j ∈ s, Admitted A (u j))

include room rt he hc in
lemma read_expand (n l : ℕ) (t : Finset α) (c : α → ℂ)
    (r : α → Finset ι) (f : α → ι → Sequence)
    (hf : ∀ b ∈ t, ∀ j ∈ r b, Admitted A (f b j))
    (h : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ, observed a A g m n s u φ =
      ∑ b ∈ t, c b * observed a A g m n (r b) (f b) φ) :
    readMany A g m n l s u = ∑ b ∈ t, c b * readMany A g m n l (r b) (f b) := by
  have ht : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id
  have hs := tendsto_finsetSum t fun b hb =>
    (readMany_limit room rt he hc (hf b hb) n l).const_mul (c b)
  symm
  refine Tendsto.limUnder_eq ?_ |>.symm
  refine hs.congr' (Eventually.filter_mono alongVolume_le ?_)
  filter_upwards [ht.eventually h,(eventually_all_finset t).mpr
    (fun b hb => usable_side (hf b hb) l),eventually_ge_atTop 26] with q hq hw ha
  have hv := Route.finset fun b hb =>
    (route_many hc room.triple he (by omega : 29 ≤ q+3) l n (hw b hb)).mul (c b)
  have hr := hv.congr (G := observed (sideAt P.L q l) A g m n s u) fun φ _ => (hq φ).symm
  simp only [finiteRead,manyPayoff,← mul_div_assoc,← Finset.sum_div]
  exact congrArg (· / vacAll A g m q n l) hr.value.symm

include room rt he hc hu in
theorem pinned_sum (n l : ℕ) (hi : i ∉ s) (t : Finset α) (c : α → ℂ) (f : α → Sequence)
    (hf : ∀ b ∈ t, Admitted A (f b)) (hw : Admitted A w)
    (h : ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ, atField (w a) φ =
      ∑ b ∈ t, c b • atField (f b a) φ) :
    pinned A g m n l i s u w = ∑ b ∈ t, c b * pinned A g m n l i s u (f b) := by
  refine read_expand room rt he hc n l t c (fun _ => insert i s)
    (fun b => Function.update u i (f b)) (fun b hb => admissible_update hu (hf b hb)) ?_
  filter_upwards [hw.field,h,(eventually_all_finset t).mpr fun b hb => (hf b hb).field] with a ht ha hf' _ φ
  rw [observed_pin _ _ _ hi (ht φ),ha φ,around_sum]
  exact sum_congr rfl fun b hb => congrArg (c b * ·) (observed_pin _ _ _ hi (hf' b hb φ)).symm

end
end ConformalPhi4.Volume
