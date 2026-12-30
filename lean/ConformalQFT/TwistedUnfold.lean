import ConformalQFT.TwistedBulk
import ConformalPhi4.Volume.Recursion

/-! The lift of a complete unmarked integrand. In the formula for the
difference of the two exponential weights, the change of sign at the
seam applies to the background and to the noise at the same time. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Lift reduce rep parent localRing Pol Slice upper lower project block down reduce_rep
  offset small_prod small inNoise Activities)
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Mesh.sites System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) unfoldEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {S : System} {g m : ℝ} {k : ℕ}
    {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid} {φ : Sm}

def wholeP (S : System) (g m : ℝ) (k : ℕ) (φ : Sm) (x : Blk) (ζ : Sm) :=
  localDifference (depth S k) (S.run g m k).g (S.run g m k).m (C S k 0) (b S k)
    (restrictSmooth 6 (by decide) {x} ζ)
    (restrictSmooth 6 (by decide) {x} (down S.L S.ε φ))

def wholeK (S : System) (g m : ℝ) (k : ℕ) (φ : Sm) (Y : Finset Blk) (ζ : Sm) :=
  evalBulk S g m k Y (down S.L S.ε φ + ζ)

lemma block_meas {H : ℕ} (hH : Odd H) (x : Blk) {R : Set R3}
    (hx : ∀ y ∈ cb x, DCutoff.euclid y ∈ R) (g m : ℂ) (c : ℝ) (ψ : Sm) :
    Measurable[MeasurableSpace.comap (Volume.observe R) inferInstance]
      (fun ζ => blockWeight H g m c (ψ+ζ) x) := by
  have h : BMS.Order.StepReg.Reg 9 (fun φ : Patch {x} => Complex.exp (-meshPotential H ∅ g m c φ)) :=
    (potential_reg 9 hH (by decide) ∅ g m c).neg.exp
  obtain ⟨U,hU⟩ := h
  exact Volume.local_activity ⟨BMS.Order.nine U,hU⟩ (fun y hy => (mem_singleton.mp hy).symm ▸ hx) ψ

lemma wholeP_eq (S : System) (g m : ℝ) (k : ℕ) (φ ζ : Sm) (x : Blk) :
    wholeP S g m k φ x ζ =
      blockWeight (depth S k) (S.run g m k).g (S.run g m k).m (C S k 0) (down S.L S.ε φ + ζ) x -
      blockWeight (depth S k) (S.run g m k).g (S.run g m k).m (b S k) (down S.L S.ε φ) x := by
  simp only [wholeP,localDifference,blockWeight,map_add,add_comm (restrictSmooth _ _ _ ζ)]

variable [NeZero S.L]

lemma copy_p (g m : ℝ) (k : ℕ) (h : Lift X f) (hp : twistedField a φ)
    (i : Volume.Site (a*S.L)) (hi : parent a S.L i ∈ X) :
    SignedCopy S.L X f ((slice S g m k a φ).p i) (wholeP S g m k φ (lower S.L f i)) := by
  let x := lower S.L f i
  have hx : Volume.residue (a*S.L) x = i := Volume.child_section h (Volume.mem_child_chart.mpr hi)
  constructor
  · intro ζ hζ
    have ht : twistedField (↑(a*S.L):ℝ) ζ := by rw [Nat.cast_mul]; exact hζ
    have hw := weight_eq (H := depth S k) S.odd.pow
      (add_twisted (down_twisted S.odd.pos S.ε hp) ht)
      (S.run g m k).g (S.run g m k).m (C S k 0) x
    have hv := block_v S g m k hp x
    rw [hx] at hw
    rw [Slice.blockV,hx] at hv
    rw [wholeP_eq,← hw,← hv]
    rfl
  · rw [funext fun ζ => wholeP_eq S g m k φ ζ (lower S.L f i)]
    exact (block_meas (H := depth S k) S.odd.pow x (fun _ h => Volume.inside_child S.odd hi h)
      _ _ _ _).sub_const _

lemma slice_local (S : System) [NeZero S.L] (g m : ℝ) (k : ℕ) (φ : Sm)
    (i : Volume.Site (a*S.L)) :
    (slice S g m k a φ).p i ∈ localRing S.L {parent a S.L i} := by
  let x := block 0 (rep i)
  have hx (y) (hy : y ∈ cb x) : DCutoff.euclid y ∈ Volume.region S.L {parent a S.L i} := by
    refine Volume.region_parent (Y := {i}) S.odd (by simp) ?_
    refine ⟨rep i,by simp,fun j => ?_⟩
    simp only [Nat.cast_one,one_mul]
    exact mem_cube.mp (cb_sub_cube hy) j
  have h := block_meas (H := depth S k) S.odd.pow x hx
    (S.run g m k).g (S.run g m k).m (C S k 0) (down S.L S.ε φ)
  exact (h.sub_const ((slice S g m k a φ).v i)).exists_eq_measurable_comp

omit [NeZero a] [NeZero S.L] in
lemma copy_k (hp : twistedField a φ) {U : Activities (a*S.L)}
    (hmatch : ∀ Y, Y.image (parent a S.L) ⊆ X → ∀ ψ, twistedField (↑(a*S.L):ℝ) ψ →
      U Y ψ = evalBulk S g m k (Y.image (lower S.L f)) ψ)
    (hr : ∀ Y, Regular (bulk S g m k Y))
    (Y : Finset (Volume.Site (a*S.L))) (hy : Y.image (parent a S.L) ⊆ X) :
    SignedCopy S.L X f (inNoise (L := S.L) S.ε φ U Y)
      (wholeK S g m k φ (Y.image (lower S.L f))) := by
  constructor
  · intro ζ hζ
    exact hmatch Y hy _ (add_twisted (down_twisted S.odd.pos _ hp)
      (by rw [Nat.cast_mul]; exact hζ))
  refine Volume.local_activity (hr _) ?_ _
  intro x hx y hy'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact Volume.inside_child S.odd (hy (mem_image_of_mem _ hi)) hy'

omit [NeZero S.L] in
theorem block_path (k : ℕ) (hsize : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (offset z)) (S.P k) (S.P k))
    (h : S.Tuned g m) (hp : twistedField a φ) {Z : Finset Blk} (hz : IsPoly S.L 1 Z) :
    let t := slice S g m k a φ
    BMS.finiteStep S.L (S.P k) (nb Z) t.blockV (wholeK S g m k φ) (wholeP S g m k φ)
      t.blockF t.blockE Z = Step.path S.F (power S.ε) S.odd k (S.P k) (S.run g m k)
        1 Z (restrictSmooth 6 (by decide) Z φ) := by
  intro t
  simp only [Step.path,if_pos hz,Step.counter_one,Step.vacuum_one]
  refine Volume.finiteStep_congr S.odd hz.2 ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Step.omitted,dif_pos hx,Step.pull,shrinkField_restrictSmooth]
    have he := block_v S g m k hp x
    simp only [blockWeight,down,← Contour.dimension] at he
    exact he
  · intro Y hy
    funext ζ
    rw [Step.factorK,dif_pos hy,double_one,shrinkField_restrictSmooth]
    simp only [wholeK,evalBulk,bulk,down,← Contour.dimension,map_add,
      add_comm (restrictSmooth _ _ _ ζ)]
  · intro x hx
    funext ζ
    rw [Step.factorP,dif_pos hx,single_one,Step.pull,shrinkField_restrictSmooth]
    simp only [wholeP,down,← Contour.dimension]
  · intro x hx W hw
    rw [dif_pos hx,restrictField_restrictSmooth]
    exact full_lift k hsize ht h hp (hz.2 _ hx) hw
  · intro x hx
    exact block_e k hsize ht h φ (hz.2 _ hx)

end
end ConformalQFT.Lattice.Mesh.Quotient
