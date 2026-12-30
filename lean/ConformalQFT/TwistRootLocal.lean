import ConformalQFT.TwistRootData

/-! Locality of the actual quotient recursion on the full space of
smooth fields. No periodicity restriction is used in this argument. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Reads Sees Local parent block reduce_rep inNoise Activities Slice down)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
attribute [local irreducible] System.run Shell.covariance meshPotential Volume.lifted
local instance (priority := high) rootLocalEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {X : Finset (Volume.Site a)}
    {α : Type*} [MeasurableSpace α] {u : α → Sm}

lemma reads_rep (hu : Sees u X) {i : Volume.Site a} (hi : i ∈ X) (n : ℕ) :
    Reads (block n (Volume.rep i)) u := by
  intro y hy
  refine hu (DCutoff.euclid y) ⟨Volume.rep i,by rwa [reduce_rep],fun j => ?_⟩
  simp only [Nat.cast_one,one_mul]
  exact mem_cube.mp (cb_sub_cube (cubeInterior_subset_cb _ hy)) j

lemma site_meas (hu : Sees u X) {i : Volume.Site a} (hi : i ∈ X)
    {M : ℕ} (hM : Odd M) (g m : ℂ) (c : ℝ) :
    Measurable fun t => siteWeight a M g m c (u t) i := by
  have he : BMS.Order.StepReg.Reg 9 (fun φ : Patch {block 0 (Volume.rep i)} =>
      Complex.exp (-meshPotential M ∅ g m c φ)) :=
    (potential_reg 9 hM (by decide) ∅ g m c).neg.exp
  obtain ⟨U,hU⟩ := he
  exact (reads_rep hu hi 0).apply ⟨BMS.Order.nine U,hU⟩

variable (S : System) (g m : ℝ) (k : ℕ)

def counter (W : Finset Blk) (l : Blk) (ψ : Patch {l}) :=
  meshExtract (depth S k) S.L (d S) (C S (k+1) 0) (delta S k)
    (coupling S g m k) (readout S g m k) W ψ

lemma counter_reg (W : Finset Blk) (l : Blk) : BMS.Order.StepReg.Reg 9 (counter S g m k W l) :=
  (extractQ_reg 9 (S.odd.pow.mul S.odd) (by decide : 4 ≤ 6) _ _ _ W).add
    (extractR_reg 9 S.odd.pow S.odd (by decide : 4 ≤ 6) _ W _)

def counterLog (φ : Sm) (W : Finset (Volume.Site a)) (i : Volume.Site a) :=
  Volume.pinnedExtract (localFull S g m k φ) W i

omit [NeZero a] in
lemma factor_eq (φ : Sm) (W : Finset (Volume.Site a)) (i : Volume.Site a) :
    (slice S g m k a φ).factor W i = Complex.exp (counterLog S g m k φ W i) := by
  rw [Slice.factor,slice]
  simp only [Pi.sub_apply,add_sub_cancel,counterLog]

lemma factor_meas (hu : Sees u X) {i : Volume.Site a} (hi : i ∈ X) (W : Finset (Volume.Site a)) :
    Measurable fun t => (slice S g m k a (u t)).factor W i := by
  simp_rw [factor_eq]
  obtain ⟨R,hR⟩ := counter_reg S g m k (Volume.lifted 1 (Volume.rep i) W) (block 1 (Volume.rep i))
  exact ((reads_rep hu hi 1).apply ⟨BMS.Order.nine R,hR⟩).cexp

variable [NeZero S.L]

lemma base_meas (hu : Sees u X) {i : Volume.Site (a*S.L)} (hi : parent a S.L i ∈ X) :
    Measurable fun t => (slice S g m k a (u t)).v i := by
  have he : Sees (fun t => down S.L S.ε (u t)) {i} := by
    intro x hx
    have hy : ({i} : Finset _).image (parent a S.L) ⊆ X := by simpa
    exact measurable_const.mul (hu _ (Volume.rescale_region S.odd.pos (Volume.region_parent S.odd hy hx)))
  exact site_meas he (mem_singleton_self _) (M := depth S k) S.odd.pow _ _ _

lemma difference_meas (hu : Sees u X) {i : Volume.Site (a*S.L)} (hi : parent a S.L i ∈ X) :
    Measurable fun t : α × Sm => (slice S g m k a (u t.1)).p i t.2 := by
  have hy : ({i} : Finset _).image (parent a S.L) ⊆ X := by simpa
  exact (site_meas (hu.down_add S.odd S.ε hy) (mem_singleton_self _) (M := depth S k)
    S.odd.pow _ _ _).sub ((base_meas S g m k hu hi).comp measurable_fst)

lemma output_meas {γ : Measure Sm} [IsFiniteMeasure γ] (hu : Sees u X)
    {U : Activities (a*S.L)} (hU : Local U) :
    Measurable fun t => (slice S g m k a (u t)).output γ (inNoise (L := S.L) S.ε (u t) U) X := by
  let b := fun t => slice S g m k a (u t)
  let K := fun t => inNoise (L := S.L) S.ε (u t) U
  have hv (i) (hi : i ∈ X) : Measurable fun t => (b t).grouped i :=
    Finset.measurable_prod _ fun x hx => base_meas S g m k hu ((mem_filter.mp hx).2.symm ▸ hi)
  have ha : Measurable fun t => ∏ i ∈ X, (b t).vac i := by
    simp only [b,Slice.vac,slice]
    exact measurable_const
  refine ha.inv.mul (Volume.extract_meas (T := Volume.Adj) univ (Volume.small a) X
    (F := fun t => (b t).factor) (K := fun t => (b t).integrated γ (K t)) hv ?_
    (fun _ hi W => factor_meas S g m k hu hi W))
  exact fun _ hy => Volume.integrated_meas (s := b) (K := K) (fun _ hi => base_meas S g m k hu hi)
    (fun _ hi => difference_meas S g m k hu hi) (fun _ hw => hU.eval (hu.down_add S.odd S.ε hw)) hy

theorem torus_local {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (ha : Odd a) :
    Local (torus hs S g m k ha) := by
  induction k generalizing a with
  | zero => intro Y; rw [torus]; exact Subring.zero_mem _
  | succ k ih =>
    apply Volume.local_of_parametric
    intro β _ v Y hv
    rw [torus]
    exact output_meas S g m k hv (ih (ha.mul S.odd))

end
end ConformalQFT.Lattice.Mesh.Quotient
