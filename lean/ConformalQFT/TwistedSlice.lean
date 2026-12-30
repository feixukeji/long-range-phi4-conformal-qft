import ConformalQFT.TwistedWeights

/-! The actual extraction on a quotient uses a distinguished lift at
the block being charged. The scalar factor and its complement are
separate, so the normalization does not depend on the field. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.StepReg.Move Moving
open Volume (Adj Lift reduce rep parent localRing Pol Slice upper lower project block
  pinnedExtract pinnedExtract_eq down reduce_rep siteG reg offset stretch)
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Mesh.sites System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) sliceEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] (S : System) (g m : ℝ) (k : ℕ)

abbrev depth := S.L^k
abbrev d := (3-2*power S.ε)/2
abbrev C := Shell.covariance S.F (power S.ε) (d S) S.L k
abbrev b := (S.L:ℝ)^(-(2*d S))*C S (k+1) 0
abbrev readout := probes (S.run g m k) (S.P k) (b S k)
abbrev coupling := scalePower S.L (d S) 4 * (S.run g m k).g
abbrev delta := added S.F (power S.ε) S.L k

def localZero := meshVacuum (depth S k) S.L (d S) (C S (k+1) 0) (delta S k)
  (coupling S g m k) (readout S g m k)

def localFull := extraction (depth S k) S.L (d S) (C S (k+1) 0) (delta S k)
  (coupling S g m k) (readout S g m k)

def weights (a : ℕ) :=
  siteWeight a (depth S k) (S.run g m k).g (S.run g m k).m (C S k 0)

def slice (a : ℕ) (φ : Sm) : Slice a S.L :=
  let u := S.run g m k
  let ψ := down S.L S.ε φ
  let v := siteWeight (a*S.L) (depth S k) u.g u.m (b S k) ψ
  let z := pinnedExtract (a := a) (localZero S g m k)
  ⟨v,fun i ζ => weights S g m k _ (ψ+ζ) i - v i,z,pinnedExtract (localFull S g m k φ)-z⟩

omit [NeZero a] in
lemma fine (φ ζ : Sm) (i : Volume.Site (a*S.L)) :
    (slice S g m k a φ).fine i ζ = weights S g m k _ (down S.L S.ε φ + ζ) i := by
  simp only [Slice.fine,slice,Pi.add_apply,Pi.constRingHom_apply,Function.const_apply,add_sub_cancel]

lemma total (a : ℕ) [NeZero a] (φ : Sm) :
    (slice S g m k a φ).total = (slice S g m k a 0).total := by
  simp only [Slice.total,Slice.vac,slice]

lemma block_v {φ : Sm} (hp : twistedField a φ) (x : Blk) :
    (slice S g m k a φ).blockV x =
      blockWeight (depth S k) (S.run g m k).g (S.run g m k).m (b S k)
        (down S.L S.ε φ) x := by
  let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
  exact weight_eq (H := depth S k) S.odd.pow (down_twisted S.odd.pos S.ε hp)
    (S.run g m k).g (S.run g m k).m (b S k) x

variable {S g m}

lemma readout_translate (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (offset z)) (S.P k) (S.P k))
    (h : S.Tuned g m) (t : Site) (X : Finset Blk) (hx : IsPoly S.L 0 X) :
    readout S g m k (tr (stretch S.L t) X) = readout S g m k X := by
  have hub := (h k).2.1.1
  exact probes_move (U := S.run g m k) S.odd ht hub.2.2.1
    (fun Y hy => (hub.2.2.2 Y hy).smooth.continuous) (b S k) t X hx

variable (hsize : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (offset z)) (S.P k) (S.P k))
    (h : S.Tuned g m) {φ : Sm} (hp : twistedField a φ)

include hsize ht h in
theorem zero_lift (φ : Sm) {x : Blk} (hx : x.lev = 1) {W : Finset Blk} (hw : W ∈ sm S.L x) :
    (slice S g m k a φ).F₀ (project a W) (Volume.residue a x) = localZero S g m k W x :=
  pinnedExtract_eq (F := localZero S g m k) hsize S.odd.pos hx hw (fun t _ =>
    vacuum_move S.odd (H := depth S k) S.odd.pow t (readout_translate k ht h t)
      (d S) (C S (k+1) 0) (delta S k) (coupling S g m k) W x)

include hsize ht h hp in
theorem full_lift {x : Blk} (hx : x.lev = 1) {W : Finset Blk} (hw : W ∈ sm S.L x) :
    (slice S g m k a φ).blockF W x = localFull S g m k φ W x := by
  simp only [Slice.blockF,slice,Pi.sub_apply,add_sub_cancel]
  refine pinnedExtract_eq (F := localFull S g m k φ) hsize S.odd.pos hx hw fun t ht' => ?_
  exact extraction_move S.odd (H := depth S k) S.odd.pow hp ht' (readout_translate k ht h t)
    (d S) (C S (k+1) 0) (delta S k) (coupling S g m k) W x

include hsize ht h in
theorem block_e (φ : Sm) {x : Blk} (hx : x.lev = 1) :
    (slice S g m k a φ).blockE x = ∑ W ∈ sm S.L x, localZero S g m k W x :=
  sum_congr rfl fun _ hw => zero_lift k hsize ht h φ hx hw

variable (S g m) [NeZero S.L]

include hp in
theorem grouped (i : Volume.Site a) :
    (slice S g m k a φ).grouped i =
      Complex.exp (-meshPotential (depth S k*S.L) ∅ (coupling S g m k)
        (scalePower S.L (d S) 2 * (S.run g m k).m) (C S (k+1) 0)
        (restrictSmooth 6 (by decide) {upper rep i} φ)) := by
  let l := upper rep i
  have hi : Lift {i} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro x hx y hy _
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
    exact ConformalPhi4.Lattice.touch_refl _
  have hc : ((univ : Finset (Volume.Site (a*S.L))).filter (fun x => parent a S.L x = i)).image
      (lower S.L rep) = kids S.L {l} := by
    have he := Volume.children_kids S.odd hi
    simp only [Volume.children,mem_singleton,image_singleton] at he
    exact he
  have hz : ∀ z ∈ ({l} : Finset Blk), z.lev = 1 := by simp [l,upper,block]
  have H := Step.weight_total S.odd (show Odd (depth S k) from S.odd.pow) (d S)
    (S.run g m k).g (S.run g m k).m (C S (k+1) 0) (restrictSmooth 6 (by decide) {l} φ) hz
  refine Eq.trans ?_ H
  rw [Slice.grouped,Extraction.wt,Extraction.wt,← hc,prod_image (Volume.lower_inj reduce_rep).injOn]
  refine prod_congr rfl fun x hx => ?_
  have hy : up (L := S.L) (lower S.L rep x) ∈ ({l} : Finset Blk) := by
    rw [Volume.up_lower,(mem_filter.mp hx).2]; exact mem_singleton_self _
  have hv := block_v S g m k hp (lower S.L rep x)
  rw [Slice.blockV,Volume.residue_lower reduce_rep] at hv
  rw [hv,Step.omitted,dif_pos hy,Step.pull,shrinkField_restrictSmooth]
  simp only [blockWeight,b,d,Contour.dimension,down]

end
end ConformalQFT.Lattice.Mesh.Quotient
