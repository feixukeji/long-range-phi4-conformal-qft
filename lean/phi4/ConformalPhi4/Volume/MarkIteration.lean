import ConformalPhi4.Volume.MarkPatch

/-! The actual torus iteration of a mark, with an arbitrary starting
depth and any initial representatives agreeing on anchored lifts. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Cluster Classical

variable {a : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {k : Data A} {j : E3 → ℝ}
  {B : Finset Blk} {y : Blk} {X : Finset (Site a)} {f : Site a → Grid}

lemma Lift.omits (hx : Lift X f) {b : Blk} (hn : residue a b ∉ X) :
    b ∉ X.image (block 0 ∘ f) := by
  intro h
  exact hn ((hx.project_blocks 0).subset (residue_mem_project a h))

lemma Lift.not_poly (hx : Lift X f) (hc : ¬ Conn Adj X) {L : ℕ} (hL : 1 ≤ L) :
    ¬ IsPoly L 0 (X.image (block 0 ∘ f)) :=
  fun h => hc ((hx.project_blocks 0) ▸ projected_conn hL h)

lemma initialMark_supported (a : ℕ) (A : D.Dynamics P ε) (k : Data A) (y : Blk) :
    Supported (initialMark a A k y) := by
  intro X hx
  rw [initialMark,dif_neg (fun h => hx h.1)]

variable [NeZero a] [NeZero P.L] {w : Activities (a*P.L)}

theorem torusOne_supported (hw : Supported w) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) :
    Supported (torusOne a A g m n j w) := by
  intro X hx
  funext φ
  have hu : Supported (weighted A a j φ w) := by
    intro Y hy
    funext ζ; simp [weighted,inNoise,hw Y hy]
  have hk : Supported (noiseK a A g m n φ) := by
    intro Y hy
    funext ζ; simp [noiseK,inNoise,torusK_supported A g m n Y hy]
  exact Slice.linear_supported _ _ (by exact_mod_cast P.L1) hk hu X hx

theorem AnchoredEq.one (hw : AnchoredEq A w k y) (ha : 29 ≤ a) (h : A.Critical g m)
    (n : ℕ) (hb : IsPoly P.L 0 B) (hy : y ∈ B) (hj : Located B j)
    (hs : Supported w) (hc : Carries w B) (hr : ∀ Y, Regular (k Y))
    (hn : AtMark A 0 (nextRegion P.L B) (relabelRemainder P.L 0 1 (oneMark A g m n j k))) :
    AnchoredEq A (torusOne a A g m n j w)
      (relabelRemainder P.L 0 1 (oneMark A g m n j k)) (parentMark P.L y) := by
  intro X f hx φ hp
  by_cases hX : Conn Adj X
  swap
  · rw [torusOne_supported hs A g m n j X hX]
    exact (hn.1 _ (hx.1.not_poly hX P.odd.pos) _).symm
  by_cases ht : ∀ b ∈ nextRegion P.L B, residue a b ∈ X
  · exact hx.1.one_eq hX ha h n hp hj.1 (hx.inside (by omega) P.odd hb hy hj ht)
      (hw.matches (hb.2 y hy) (by omega) hx) hr
  push Not at ht
  obtain ⟨b,hb',ht⟩ := ht
  rw [hc.one A g m n j b hb' X ht]
  exact (hn.2.1 _ (fun hh => hx.1.omits ht (hh hb')) _).symm

def march (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ)
    (w : ∀ a : ℕ, Activities a) : ℕ → (a : ℕ) → [NeZero a] → Activities a
  | 0, a, _ => w a
  | i+1, a, _ => torusOne a A g m (n+i) (sourceAt P.L (scalingDimension ε) j i)
      (march A g m n j w i (a*P.L))

def Corresponds (A : D.Dynamics P ε) (κ : ℝ) (B : Finset Blk) (y : Blk)
    (w : Activities a) (k : Data A) : Prop :=
  Controlled κ w ∧ Supported w ∧ Carries w B ∧ AnchoredEq A w k y

omit [NeZero P.L] in
theorem initialMark_corresponds {κ : ℝ} (ha : 3 ≤ a) {v : Family A}
    (hk : Input A κ B v) (hy : y ∈ B) :
    Corresponds A κ B y (initialMark a A (values v) y) (values v) :=
  ⟨initialMark_controlled hk y,initialMark_supported a A (values v) y,Carries.initial hk y,initialMark_eq ha hk hy⟩

theorem march_eq (h : A.Critical g m) (H : Strong A (81*P.κ) (81*P.κ')) (he : P.A*ε ≤ P.cL)
    (n : ℕ) (hy : y ∈ B) (hj : Located B j) {w : ∀ a, Activities a}
    (hw : ∀ a, [NeZero a] → 29 ≤ a → Corresponds A (2*P.κ) B y (w a) k)
    (hi : ∀ i, IsPoly P.L 0 (regionAt P.L B i) ∧
      AtMark A 0 (regionAt P.L B i) (propagate A g m n j k i))
    (i : ℕ) (ha : 29 ≤ a) :
    Corresponds A (if i = 0 then 2*P.κ else P.κ) (regionAt P.L B i)
      ((parentMark P.L)^[i] y) (march A g m n j w i a) (propagate A g m n j k i) := by
  induction i generalizing a with
  | zero => simpa only [if_true,march,propagate,regionAt,Function.iterate_zero,Function.id_def]
      using hw a ha
  | succ i ih =>
    obtain ⟨hu,hs,hc,hk⟩ := ih (a := a*P.L) (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))
    have hu' := hu.mono (show (if i = 0 then 2*P.κ else P.κ) ≤ 2*P.κ by
      split <;> linarith [P.κp])
    have hy' : (parentMark P.L)^[i] y ∈ regionAt P.L B i := by
      clear hu hs hc hk hu' ih
      induction i with
      | zero => exact hy
      | succ i ih =>
        rw [Function.iterate_succ_apply',regionAt_succ]
        exact mem_image_of_mem _ (mem_image_of_mem _ ih)
    have hj' := hj.iterate P.odd (scalingDimension ε) i
    rw [if_neg (Nat.succ_ne_zero i),regionAt_succ,Function.iterate_succ_apply',march,propagate]
    refine ⟨torusOne_controlled ha h _ H he hu' hj'.1 (hc.source P.odd hj'),
      torusOne_supported hs _ _ _ _ _,hc.one _ _ _ _ _,
      hk.one ha h _ (hi i).1 hy' hj' hs hc (hi i).2.2.2 ?_⟩
    rw [← regionAt_succ,← propagate]
    exact (hi _).2

omit [NeZero a] [NeZero P.L] in
theorem MarkInput.march {C : ℝ} (H : MarkInput D P C) (hb : Boosted P 81) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m →
      ∀ (n : ℕ) (B : Finset Blk) (v : Family A) (j : E3 → ℝ),
      Input A (2*P.κ) B v → Located B j → ∀ y ∈ B, ∀ i a : ℕ, ∀ [NeZero P.L] [NeZero a], 29 ≤ a →
        Corresponds A (if i = 0 then 2*P.κ else P.κ) (regionAt P.L B i)
          ((parentMark P.L)^[i] y)
          (Volume.march A g m n j (fun b => initialMark b A (values v) y) i a)
          (propagate A g m n j (values v) i) := by
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), P.A*e ≤ P.cL := by
    have hl : 0 < P.cL / P.A := div_pos P.clp P.Ap
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hl)] with e he
    rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp (le_of_lt he)
  filter_upwards [H.iteration,hb.strong D,ht] with ε hi hf he
  intro A g m h n B v j hv hj y hy i a _ _ ha
  refine march_eq h (hf A) he n hy hj
    (fun _ _ ha => initialMark_corresponds (by omega) hv hy) ?_ i ha
  intro t
  obtain ⟨v',he',hv'⟩ := hi A g m h n B v j hv hj t
  rw [← he']
  exact ⟨hv'.1,hv'.2.1⟩

end
end ConformalPhi4.Volume
