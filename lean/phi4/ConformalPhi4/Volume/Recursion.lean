import ConformalPhi4.Volume.Corners
import ConformalPhi4.Volume.LocalTrace

/-! Start with zero activity on the fine torus. The radius argument of
torusK is the period at the *current* scale. -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Classical

lemma Lift.project_blocks {a : ℕ} {X : Finset (Site a)} {f : Site a → Grid}
    (hx : Lift X f) (i : ℕ) : project a (X.image (block i ∘ f)) = X := by
  rw [project,image_image]
  exact (image_congr (g := id) (fun x hy => hx.sectionOn x hy)).trans image_id

local instance (priority := high) recEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {X : Finset (Site a)} {f : Site a → Grid} {φ : Sm}
  {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε g m : ℝ}
  {A : D.Dynamics P ε} [NeZero P.L] {γ : Measure Sm}

def lawAt (_A : D.Dynamics P ε) (a : ℕ) :=
  (D.exists_gaussian (scalingDimension ε) P.odd.pos 1 (a-3)).choose

omit [NeZero P.L] in
theorem lawAt_spec (A : D.Dynamics P ε) (a : ℕ) :
    ShellLaw D (scalingDimension ε) a P.L (lawAt A a) :=
  (D.exists_gaussian (scalingDimension ε) P.odd.pos 1 (a-3)).choose_spec

def inNoise {b L : ℕ} (e : ℝ) (φ : Sm) (K : Activities b) : Activities b :=
  fun Y ζ => K Y (down L e φ + ζ)

def torusK (A : D.Dynamics P ε) (g m : ℝ) :
    ℕ → (a : ℕ) → [NeZero a] → Activities a
  | 0, _, _ => 0
  | n+1, a, _ => fun X φ =>
      (actual a A g m n φ).output (lawAt A a)
        (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))) X

theorem torusK_zero (A : D.Dynamics P ε) (g m : ℝ) :
    torusK A g m 0 a = 0 := by rw [torusK]

theorem torusK_step (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (law : ShellLaw D (scalingDimension ε) a P.L γ) (X : Finset (Site a)) (φ : Sm) :
    torusK A g m (n+1) a X φ =
      (actual a A g m n φ).output γ (inNoise (L := P.L) ε φ (torusK A g m n (a*P.L))) X := by
  rw [torusK,(lawAt_spec A a).unique law]

theorem torusK_supported (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) :
    Supported (torusK A g m n a) := by
  induction n generalizing a with
  | zero => intro X _; rw [torusK]; rfl
  | succ n ih =>
    intro X hx
    funext φ
    rw [torusK]
    apply Slice.output_supported _ _ (by exact_mod_cast P.L1) _ X hx
    intro Y hy
    funext ζ
    rw [inNoise,ih Y hy]; rfl

def Matches (A : D.Dynamics P ε) (K : Activities (a*P.L)) (k : Data A)
    (X : Finset (Site a)) (f : Site a → Grid) : Prop :=
  ∀ Y, Y.image (parent a P.L) ⊆ X → ∀ ψ ∈ periodicSet (↑(a*P.L):ℝ),
    K Y ψ = evalData A k (Y.image (lower P.L f)) ψ

omit [NeZero a] [NeZero P.L] in
theorem Matches.copy {K : Activities (a*P.L)} {k : Data A}
    (hm : Matches A K k X f) (hr : ∀ Y, Regular (k Y)) (hp : φ ∈ periodicSet a)
    (Y : Finset (Site (a*P.L))) (hy : Y.image (parent a P.L) ⊆ X) :
    Copy P.L X f (inNoise (L := P.L) ε φ K Y)
      (fun ζ => evalData A k (Y.image (lower P.L f)) (down P.L ε φ + ζ)) := by
  constructor
  · intro ζ hζ
    apply hm Y hy
    rw [Nat.cast_mul]
    exact fun x z => congrArg₂ (· + ·) (down_periodic P.odd.pos hp ε x z) (hζ x z)
  · refine local_activity (hr _) ?_ _
    intro l hl y hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact inside_child P.odd (hy (mem_image_of_mem _ hx)) hy'

omit [NeZero P.L] in
theorem regular_bulk (h : A.Critical g m) (n : ℕ) (Y) : Regular (A.bulkInput g m n Y) := by
  obtain ⟨k,hk⟩ := h.represents n
  exact ⟨k Y,congrFun hk Y⟩

theorem Lift.bulk_step (hx : Lift X f) (hc : Conn Adj X)
    (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) (hp : φ ∈ periodicSet a)
    (hm : Matches A (torusK A g m n (a*P.L)) (A.bulkInput g m n) X f) :
    torusK A g m (n+1) a X φ =
      evalData A (A.bulkInput g m (n+1)) (X.image (block 0 ∘ f)) φ := by
  rw [background_update h n 0 0 0,hx.relabel hc,torusK]
  refine hx.actual_corner hc ha h n hp (lawAt_spec A a) _ _ _ _ _ ?_
  intro Y hy
  unfold fineCorner
  simpa only [zero_mul,add_zero] using hm.copy (regular_bulk h n) hp Y hy

/-- This equality is valid even for disconnected subsets of a lift. -/
theorem torusK_eq (h : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) (hx : Lift X f)
    (hp : φ ∈ periodicSet a) :
    torusK A g m n a X φ = evalData A (A.bulkInput g m n) (X.image (block 0 ∘ f)) φ := by
  induction n generalizing a X f φ with
  | zero => rw [torusK_zero,bare_input]; rfl
  | succ n ih =>
    by_cases hc : Conn Adj X
    · refine hx.bulk_step hc ha h n hp ?_
      intro Y hy ψ hψ
      have hs : Y ⊆ children P.L X := fun y hY =>
        mem_child_chart.mpr (hy (mem_image_of_mem _ hY))
      exact ih (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))
        ((hx.children (by omega) P.odd (by exact_mod_cast P.L1)).mono hs) hψ
    · have hn : ¬ IsPoly P.L 0 (X.image (block 0 ∘ f)) := by
        intro hu
        have he : project a (X.image (block 0 ∘ f)) = X := hx.project_blocks 0
        exact hc (he ▸ projected_conn P.odd.pos hu)
      rw [torusK_supported A g m (n+1) X hc,background_update h n 0 0 0,evalData,
        relabelRemainder_supported _ _ hn]
      rfl

theorem Lift.matches_bulk (hx : Lift X f) (ha : 29 ≤ a) (h : A.Critical g m) (n : ℕ) :
    Matches A (torusK A g m n (a*P.L)) (A.bulkInput g m n) X f := by
  intro Y hy ψ hψ
  have hs : Y ⊆ Volume.children P.L X := fun y hY =>
    mem_child_chart.mpr (hy (mem_image_of_mem _ hY))
  exact torusK_eq h n (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos))
    ((hx.children (by omega) P.odd (by exact_mod_cast P.L1)).mono hs) hψ

end
end ConformalPhi4.Volume
