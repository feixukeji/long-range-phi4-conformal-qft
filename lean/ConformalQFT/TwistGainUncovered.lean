import ConformalQFT.TwistGainWeights

/-! The unoccupied children, including those of winding sets, are
charged once per parent by deleting sites in the coarse potential. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Gain
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (reg rep reduce reduce_rep parent children lower upper down along)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
attribute [local irreducible] System.run Shell.covariance meshPotential
attribute [local instance high] siteEq

variable {a L : ℕ} [NeZero a] [NeZero L] {X : Finset (Volume.Site a)}

def below (L : ℕ) (Y : Finset (Volume.Site (a*L))) := Y.image (lower L (rep (a := a)))

lemma all_children (ho : Odd L) (X : Finset (Volume.Site a)) :
    below L (children L X) = kids L (blocks X) := by
  ext z
  rw [blocks,mem_kids ho (Volume.upper_level rep X)]
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [Volume.up_lower]
    exact mem_image_of_mem _ (Volume.mem_child_chart.mp hi)
  intro hz
  obtain ⟨i,hi,he⟩ := mem_image.mp hz
  have hp : rep i = ConformalPhi4.Lattice.par L z.pos := congrArg Blk.pos he
  have hl : 1 = z.lev + 1 := congrArg Blk.lev he
  let x := reduce (a*L) z.pos
  have hx : parent a L x = i := by
    unfold x
    rw [Volume.parent_reduce,← hp,reduce_rep]
  refine mem_image.mpr ⟨x,Volume.mem_child_chart.mpr (hx.symm ▸ hi),
    Blk.ext (show 0 = z.lev by omega) ?_⟩
  exact Volume.eq_of_parent ho (Volume.residue_lower reduce_rep x) (by
    change ConformalPhi4.Lattice.par L (Volume.childLift L rep x) = _
    rw [Volume.par_childLift,hx,hp])

variable {S : System} [NeZero S.L] {g m x A : ℝ} {k : ℕ}
    {Y : Finset (Volume.Site (a*S.L))}

def freePart (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (X : Finset (Volume.Site a))
    (Y : Finset (Volume.Site (a*S.L))) (φ : Sm) :=
  ∏ i ∈ children S.L X \ Y, (slice S g m k a φ).v i

def fourth (S : System) (k : ℕ) (X : Finset (Volume.Site a)) (Y : Finset (Volume.Site (a*S.L)))
    (φ : Sm) := quartic (depth S k * S.L) (region (depth S k) (below S.L Y)) (patch X φ)

omit [NeZero a] in
lemma fourth_nn (S : System) (k : ℕ) (X : Finset (Volume.Site a))
    (Y : Finset (Volume.Site (a*S.L))) (φ : Sm) : 0 ≤ fourth S k X Y φ := by
  unfold fourth quartic
  exact sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)

lemma free_eq (g m : ℝ) (k : ℕ) (hy : Y ⊆ children S.L X) {φ : Sm} (hp : twistedField a φ) :
    freePart S g m k X Y φ =
      Complex.exp (-meshPotential (depth S k * S.L) (region (depth S k) (below S.L Y))
        (coupling S g m k) (scalePower S.L (d S) 2 * (S.run g m k).m)
        (C S (k+1) 0) (patch X φ)) := by
  have hz : ∀ z ∈ blocks X, z.lev = 1 := Volume.upper_level _ _
  have hu : below S.L Y ⊆ kids S.L (blocks X) := by
    rw [← all_children S.odd]
    exact image_mono _ hy
  have he := Step.weight_uncovered S.odd (show Odd (depth S k) from S.odd.pow)
    (d S) (S.run g m k).g (S.run g m k).m (C S (k+1) 0) (patch X φ) hz hu
  refine Eq.trans ?_ he
  have hinj : Function.Injective (lower S.L (rep (a := a))) := Volume.lower_inj reduce_rep
  rw [Extraction.wt,← all_children S.odd,below,below,← image_sdiff _ _ hinj,
    prod_image hinj.injOn]
  refine prod_congr rfl fun i hi => ?_
  have ht : up (L := S.L) (lower S.L rep i) ∈ blocks X := by
    rw [Volume.up_lower]
    exact mem_image_of_mem _ (Volume.mem_child_chart.mp (mem_sdiff.mp hi).1)
  have hv := block_v S g m k hp (lower S.L rep i)
  rw [Volume.Slice.blockV,Volume.residue_lower reduce_rep] at hv
  rw [hv,Step.omitted,dif_pos ht,Step.pull,patch,shrinkField_restrictSmooth]
  simp only [blockWeight,b,d,Contour.dimension,down]

variable {hA : 1 ≤ A} (P : Params hA S x g m k)

include P in
lemma free_jet (hy : Y ⊆ children S.L X) {φ f : Sm}
    (hp : twistedField a φ) (hf : Dir (2*rad S x) X f) :
    let U := along (freePart S g m k X Y) φ f
    ContDiff ℝ 9 U ∧ Jn 9 U 0 ≤ 2^X.card * Real.exp (-(x/4)*fourth S k X Y φ) := by
  obtain ⟨h₁,h₂,h₃⟩ := P.scaled
  have hh := stable_line hA ((show Odd (depth S k) from S.odd.pow).mul S.odd)
    (region (depth S k) (below S.L Y)) (amp_one S) P.small.1 P.cap h₁ h₂ h₃ P.cov
    (by linarith [P.pos] : 0 < 2*rad S x) P.width_two (patch X φ) (patch X f)
    (patch_dir hf (by linarith [P.pos]))
  have he : along (freePart S g m k X Y) φ f = fun t : ℝ =>
      Complex.exp (-meshPotential (depth S k * S.L) (region (depth S k) (below S.L Y))
        (coupling S g m k) (scalePower S.L (d S) 2 * (S.run g m k).m)
        (C S (k+1) 0) (patch X φ + t • patch X f)) := by
    funext t
    rw [along,free_eq g m k hy (hf.line hp t),map_add,map_smul]
  have hc : (blocks X).card = X.card := card_image_of_injective _ (Volume.upper_inj reduce_rep)
  rw [hc] at hh
  rw [he]
  exact hh

end
end ConformalQFT.Lattice.Mesh.Quotient.Gain
