import ConformalQFT.TwistAgreeRead

/-! A centred chart identifies the prescribed sets with their residues.
The period threshold here is independent of the numerical parameters
of the orbit and of the marked activity. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Level Lift project block reduce parent upper lower nextRegion
  Carries Supported Activities regionAt)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
local instance (priority := high) agreeEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} {D X : Finset Blk}

def InWindow (a : ℕ) (D X : Finset Blk) : Prop :=
  ∃ r, 2*r+2 ≤ a ∧ D ⊆ Volume.window r ∧ X ⊆ Volume.window r

lemma in_window (hd : Level D) (hx : Level X) : ∀ᶠ a in atTop, InWindow a D X := by
  obtain ⟨r,hr,ht⟩ := ((Volume.window_eventually hd).and (Volume.window_eventually hx)).exists
  exact (eventually_ge_atTop (2*r+2)).mono fun _ h => ⟨r,h,hr,ht⟩

lemma next_level (L : ℕ) (D : Finset Blk) : Level (nextRegion L D) := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := mem_image.mp hl
  rfl

lemma previous_level (ho : Odd L) {Y : Finset Blk} (hY : Y ⊆ kids L (raised X)) :
    Level Y := kid_level L (raised_lev X) fun _ hy => (mem_kids ho (raised_lev X)).mp (hY hy)

lemma InWindow.chart (h : InWindow a D X) :
    ∃ f : Volume.Site a → Volume.Grid, Lift (project a X) f ∧
      (project a X).image (block 0 ∘ f) = X := by
  obtain ⟨r,hr,_,hx⟩ := h
  exact ⟨_,(Volume.chart_lift hr).mono (Volume.chart_contains a hx),Volume.chart_section hr hx⟩

lemma InWindow.sub (h : InWindow a D X) (hd : project a D ⊆ project a X) : D ⊆ X := by
  obtain ⟨r,hr,hD,hX⟩ := h
  have hm := image_mono (block 0 ∘ Volume.unchart a r) hd
  rwa [Volume.chart_section hr hD,Volume.chart_section hr hX] at hm

lemma restore {f : Volume.Site a → Volume.Grid} (hh : Lift (project a X) f)
    (he : (project a X).image (block 0 ∘ f) = X) {x : Blk} (hx : x ∈ X) :
    f (Volume.residue a x) = x.pos := by
  obtain ⟨i,hi,hi'⟩ := mem_image.mp (he.symm ▸ hx : x ∈ (project a X).image (block 0 ∘ f))
  subst x
  change f (reduce a (f i)) = f i
  rw [hh.sectionOn i hi]

lemma raised_eq {f : Volume.Site a → Volume.Grid}
    (he : (project a X).image (block 0 ∘ f) = X) :
    (project a X).image (upper f) = raised X := by
  refine Eq.trans ?_ (congrArg raised he)
  rw [raised,image_image]
  rfl

lemma inside (ho : Odd L) {f : Volume.Site a → Volume.Grid} (hh : Lift (project a X) f)
    (he : (project a X).image (block 0 ∘ f) = X) (hD : nextRegion L D ⊆ X)
    {y : R3} (hy : Located D y) :
    y ∈ Volume.liftedRegion L (project a X) f := by
  obtain ⟨b,hb,hy⟩ := hy
  have ht : parentMark L b ∈ X :=
    hD (mem_image_of_mem _ (mem_image_of_mem _ hb))
  refine ⟨_,Volume.residue_mem_project a ht,?_⟩
  rw [restore hh he ht]
  exact Volume.inside_parent ho hy

lemma in_range [NeZero a] {U : Activities a} (h : InWindow a D X)
    (hu : Carries U D) (hs : Supported U) (hl : 1 ≤ L)
    (hne : U (project a X) ≠ 0) : IsPoly L 0 X ∧ D ⊆ X := by
  obtain ⟨f,hf,he⟩ := h.chart
  have hc : Cluster.Conn Volume.Adj (project a X) := by_contra fun hn => hne (hs _ hn)
  refine ⟨he ▸ hf.polymer hc hl 0,h.sub ?_⟩
  intro i hi
  obtain ⟨b,hb,rfl⟩ := Volume.project_witness hi
  exact by_contra fun hx => hne (hu b hb _ hx)

lemma march_support {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (hL : 1 < S.L)
    (hd : IsPoly S.L 0 D) (j : Sm → ℝ) (ψ : ℕ → Sm) (i : ℕ)
    [NeZero a] (ha : Odd a) : Supported (march hs S g m k D j ψ i ha).2 := by
  induction i generalizing a with
  | zero => rw [march]; exact seed_supported hs hL hd _
  | succ i ih =>
    have hp := region_poly S.odd hd i
    have hp' := region_poly S.odd hd (i+1)
    rw [Volume.regionAt_succ] at hp'
    intro Y hy
    have h₁ := forward_supported hs (ha := ha) (g := g) (m := m) (k := k+i) hL
      (ih (ha.mul S.odd)) (exponent (source S.L S.ε j i)) Y hy
    have h₂ := seed_supported hs (ha := ha) (g := g) (m := m) (k := k+i+1) hL hp' 0 Y hy
    have h₃ := forward_supported hs (ha := ha) (g := g) (m := m) (k := k+i) hL
      (seed_supported hs (ha := ha.mul S.odd) (g := g) (m := m) (k := k+i) hL hp 0)
      (error (source S.L S.ε j i)) Y hy
    rw [march]
    simp only [transfer,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,h₁,h₂,h₃,smul_zero,sub_zero,add_zero]

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
