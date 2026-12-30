import ConformalPhi4.Volume.InitialMark
import ConformalPhi4.WardTransfer

/-! Transport of the chosen anchor along the lift. A connected anchor
need not fit in a predetermined coordinate chart. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Cluster Classical

lemma residue_mem_project (a : ℕ) {B : Finset Blk} {b : Blk} (hb : b ∈ B) :
    residue a b ∈ project a B := mem_image_of_mem _ hb

local instance (priority := high) patchMarkEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {k : Data A} {j : E3 → ℝ}
  {B : Finset Blk} {y : Blk} {X : Finset (Site a)} {f : Site a → Grid} {w : Activities a}

def Carries (w : Activities a) (B : Finset Blk) := ∀ b ∈ B, At (residue a b) w

lemma residue_up (L : ℕ) [NeZero L] (b : Blk) :
    residue a (parentMark L b) = parent a L (residue (a*L) b) := (parent_reduce b.pos).symm

omit [NeZero a] [NeZero L] in
lemma Lift.align (hx : Lift X f) (ha : 3 ≤ a) (hb : IsPoly L 0 B) (hL : 0 < L)
    (hy : y ∈ B) (h : ∀ b ∈ B, residue a b ∈ X) (he : f (residue a y) = y.pos) :
    ∀ b ∈ B, f (residue a b) = b.pos := by
  have ht : B.filter (fun b => f (residue a b) = b.pos) = B := by
    refine hb.1.2 _ (filter_subset _ _) ⟨_,mem_filter.mpr ⟨hy,he⟩⟩ ?_
    intro b hb' c hc hn hbc
    obtain ⟨hm,he'⟩ := mem_filter.mp hb'
    have hj : ConformalPhi4.Lattice.Touch b.pos c.pos := by
      have hv := (tch_same hL 0 b.pos c.pos).mp
      exact hv (by rwa [show (⟨0,b.pos⟩:Blk) = b from Blk.ext (hb.2 _ hm).symm rfl,
        show (⟨0,c.pos⟩:Blk) = c from Blk.ext (hb.2 _ hc).symm rfl])
    have hu := hx.edges _ (h b hm) _ (h c hc) (adj_reduce hj)
    rw [he'] at hu
    refine hn (mem_filter.mpr ⟨hc,?_⟩)
    funext i
    apply eq_of_close (a := a) (congrFun (hx.sectionOn _ (h c hc)) i)
    rw [abs_lt]
    have := abs_le.mp (hu i)
    have := abs_le.mp (hj i)
    omega
  intro b hh
  exact (mem_filter.mp (ht.symm ▸ hh : b ∈ B.filter (fun b => f (residue a b) = b.pos))).2

lemma RootedAt.child (hy : y.lev = 0) (h : RootedAt (parentMark L y) X f) (ha : 3 ≤ a)
    (ho : Odd L) (hL : 1 < L) {Y : Finset (Site (a*L))}
    (hs : Y.image (parent a L) ⊆ X) : RootedAt y Y (childLift L f) := by
  refine ⟨(h.1.children ha ho hL).mono (fun _ hi => mem_child_chart.mpr
    (hs (mem_image_of_mem _ hi))),fun hi => ?_⟩
  have hm : residue a (parentMark L y) ∈ X := by
    rw [residue_up]; exact hs (mem_image_of_mem _ hi)
  have hk : y ∈ kids L (X.image (upper f)) := by
    rw [mem_kids ho (upper_level _ _)]
    exact mem_image.mpr ⟨_,hm,Blk.ext (congrArg (·+1) hy.symm) (h.2 hm)⟩
  exact congrArg Blk.pos (h.1.lower_residue ho hk)

omit [NeZero L] in
lemma inside_parent (ho : Odd L) {b : Blk} {z : E3} (hz : z ∈ cube b.pos) :
    InBox L (parentMark L b).pos (euclid z) := by
  have ht := mem_cube.mp (shrink_cube ho b ⟨z,hz,rfl⟩)
  have hp : 0 < (L:ℝ) := by exact_mod_cast ho.pos
  intro i
  have h : |(L:ℝ)⁻¹*z i - ((up (L := L) b).pos i:ℝ)| ≤ 1/2 := ht i
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_inv_cancel_left₀ hp.ne'] at hh
  exact hh.trans_eq (by ring)

lemma Carries.source {w : Activities (a*L)} (hw : Carries w B) (ho : Odd L) (hj : Located B j) :
    SupportsSource a L w j := by
  intro Y hy z hz
  obtain ⟨b,hb,hh⟩ := hj.2 z hz
  have hi : residue (a*L) b ∈ Y := by_contra fun h => hy (hw b hb Y h)
  refine ⟨(parentMark L b).pos,?_,inside_parent ho hh⟩
  change residue a (parentMark L b) ∈ _
  rw [residue_up]
  exact mem_image_of_mem _ hi

omit [NeZero a] [NeZero L] in
lemma Carries.initial {κ : ℝ} {v : Family A} (hk : Input A κ B v) (y : Blk) :
    Carries (initialMark a A (values v) y) B := by
  intro b hb Y hn
  exact by_contra fun h => hn (initialMark_anchor a hk y h (residue_mem_project a hb))

variable [NeZero P.L] {w : Activities (a*P.L)}

lemma Carries.one (hw : Carries w B) (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (j : E3 → ℝ) :
    Carries (torusOne a A g m n j w) (nextRegion P.L B) := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  intro Y hn
  funext φ
  have hk : At (residue (a*P.L) y) (weighted A a j φ w) := by
    intro U hu; funext ζ
    simp [weighted,inNoise,hw y hy U hu]
  rw [torusOne]
  exact Slice.linear_at _ _ _ hk Y (by rw [← residue_up]; exact hn)

theorem AnchoredEq.matches (hw : AnchoredEq A w k y) (hy : y.lev = 0)
    (ha : 3 ≤ a) (hx : RootedAt (parentMark P.L y) X f) :
    Matches A w k X f :=
  fun Y hs => hw Y _ (hx.child hy ha P.odd (by exact_mod_cast P.L1) hs)

omit [NeZero a] [NeZero P.L] in
theorem RootedAt.inside (hx : RootedAt (parentMark P.L y) X f) (ha : 3 ≤ a)
    (ho : Odd P.L) (hb : IsPoly P.L 0 B) (hy : y ∈ B)
    (hj : Located B j) (hs : ∀ b ∈ nextRegion P.L B, residue a b ∈ X) :
    Inside j (liftedRegion P.L X f) := by
  have hmem (b) (hb : b ∈ B) : parentMark P.L b ∈ nextRegion P.L B :=
    mem_image_of_mem _ (mem_image_of_mem _ hb)
  have hp : IsPoly P.L 0 (nextRegion P.L B) :=
    isPoly_blockAtLayer ho.pos (cover_poly ho hb)
  have he := hx.1.align ha hp ho.pos (hmem y hy) hs (hx.2 (hs _ (hmem y hy)))
  intro z hz
  obtain ⟨b,hb',hh⟩ := hj.2 z hz
  exact ⟨_,hs _ (hmem b hb'),by rw [he _ (hmem b hb')]; exact inside_parent ho hh⟩

end
end ConformalPhi4.Volume
