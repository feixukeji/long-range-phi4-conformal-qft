import ConformalQFT.TwistedObservation
import ConformalPhi4.Volume.ShiftSplit

/-! Collect the families meeting a prescribed region, before applying
the source. All weights in the exterior see the unshifted field. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Z Marked Activities Local Sees At Carries Supported project block reg parent
  regionAt nextRegion observe reduce_rep rep)
open Cluster Polymer Extraction Ins
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) seedEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a : ℕ} [NeZero a] {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    {S : System} [NeZero S.L] {g m : ℝ} {k : ℕ} {ha : Odd a}
    {B : Finset Blk} {X : Finset (Volume.Site a)} {ψ : Sm}

def seed (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0) (S : System) [NeZero S.L] (g m : ℝ)
    (k : ℕ) (ha : Odd a) (B : Finset Blk) (ψ : Sm) : Activities a :=
  fun Y φ => unitA Adj Y (weights S g m k a (φ+ψ))
    (End.evalA (torus hs S g m k ha) (φ+ψ)) (project a B) Y

lemma seed_carries (ψ : Sm) (B : Finset Blk) : Carries (seed hs S g m k ha B ψ) B := by
  intro x hx Y hy
  funext φ
  exact by_contra fun hn => hy (Volume.unit_contains hn (Volume.residue_mem_project a hx))

lemma seed_supported (hL : 1 < S.L) (hb : IsPoly S.L 0 B) (ψ : Sm) :
    Supported (seed hs S g m k ha B ψ) := by
  intro X hX
  funext φ
  exact by_contra fun hn => hX (Volume.unit_conn (fun _ _ => Volume.adj_symm)
    (Volume.projected_conn S.odd.pos hb)
    (Volume.support_at (torus_supported hs ha S hL g m k) (φ+ψ)) hn)

lemma forward_carries {W : Activities (a*S.L)} (hw : Carries W B) (j : Sm → ℂ) :
    Carries (forward hs S g m k ha j W) (nextRegion S.L B) := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (Volume.residue_up (a := a) S.L y).symm ▸
    forward_at hs (ha := ha) (S := S) (k := k) (g := g) (m := m) (hw y hy) j

lemma forward_supported (hL : 1 < S.L) {W : Activities (a*S.L)} (hw : Supported W) (j : Sm → ℂ) :
    Supported (forward hs S g m k ha j W) := by
  intro X hX
  funext φ
  have hu : Supported (insertNoise S.L S.ε φ j W) := by
    intro Y hy
    funext ζ; simp [insertNoise,Volume.inNoise,hw Y hy]
  have hk : Supported (background hs S g m k ha φ) := by
    intro Y hy
    funext ζ; simp [background,Volume.inNoise,torus_supported hs (ha.mul S.odd) S hL g m k Y hy]
  exact Volume.Slice.linear_supported _ _ hL hk hu X hX

omit [NeZero S.L] in
lemma sees_weight {α : Type} [MeasurableSpace α] {u : α → Sm}
    (hu : Sees u X) (S : System) (g m : ℝ) (k : ℕ) {i : Volume.Site a} (hi : i ∈ X) :
    Measurable fun t => weights S g m k a (u t) i := by
  let x := block 0 (rep i)
  have hx : ∀ y ∈ cb x, DCutoff.euclid y ∈ Volume.region 1 X := by
    intro y hy
    refine ⟨rep i,by rwa [reduce_rep],fun j => ?_⟩
    simp only [Nat.cast_one,one_mul]
    exact mem_cube.mp (cb_sub_cube hy) j
  have hm := block_meas (H := depth S k) S.odd.pow x hx (S.run g m k).g (S.run g m k).m
    (C S k 0) 0
  simp only [zero_add] at hm
  obtain ⟨f,hf,he⟩ := hm.exists_eq_measurable_comp
  change Measurable ((fun ζ => blockWeight (depth S k) (S.run g m k).g (S.run g m k).m
    (C S k 0) ζ x) ∘ u)
  rw [he]
  exact hf.comp (measurable_pi_lambda _ fun y => hu y.val y.property)

lemma seed_local (h : Local (torus hs S g m k ha)) (B : Finset Blk) (ψ : Sm) :
    Local (seed hs S g m k ha B ψ) := by
  apply Volume.local_of_parametric
  intro β _ u X hu
  have hu' : Sees (fun t => u t + ψ) X := fun y hy => (hu y hy).add measurable_const
  refine Finset.measurable_sum _ fun C hC => Measurable.mul
    (Finset.measurable_prod _ fun i hi => sees_weight hu' S g m k ?_)
    (Finset.measurable_prod _ fun Y hy => h.eval ?_)
  · rw [← (mem_filter.mp hC).2]; exact mem_union_left _ (mem_sdiff.mp hi).1
  have hh := (mem_fams.mp (Volume.fat_info (mem_filter.mp hC).1).1).1 Y hy
  rintro z ⟨b,hb,hz⟩
  exact hu' z ⟨b,hh hb,hz⟩

def Outside (a : ℕ) (B : Finset Blk) (ψ : Sm) :=
  ∀ s : Finset (Volume.Site a), Disjoint (project a B) s →
    ∀ φ, observe (Volume.region 1 s) (φ+ψ) = observe (Volume.region 1 s) φ

lemma split_seed (hl : Local (torus hs S g m k ha)) (h : Outside a B ψ) (φ : Sm) :
    gas hs S g m k ha (φ+ψ) = marked hs S g m k ha (seed hs S g m k ha B ψ) φ := by
  rw [gas,← Volume.unit _ _ (project a B),marked]
  refine sum_congr rfl fun X _ => ?_
  rw [Volume.unit_local (subset_univ X)]
  by_cases hb : project a B ⊆ X
  swap
  · have hz : seed hs S g m k ha B ψ X φ = 0 :=
      by_contra fun hn => hb (Volume.unit_contains hn)
    simp only [End.evalA,seed] at hz ⊢
    rw [hz,zero_mul,zero_mul]
  refine congrArg (_ * ·) (gOut_congr Volume.adj_refl ?_ ?_)
  · intro i _ hi
    have hd : Disjoint (project a B) {i} := disjoint_singleton_right.mpr fun hx => hi (hb hx)
    let : MeasurableSpace Sm := MeasurableSpace.comap (observe (Volume.region 1 {i})) inferInstance
    have hm := sees_weight (Volume.sees_self {i}) S g m k (mem_singleton_self i)
    obtain ⟨f,_,he⟩ := hm.exists_eq_measurable_comp
    exact (congrFun he (φ+ψ)).trans ((congrArg f (h _ hd φ)).trans (congrFun he φ).symm)
  intro Y _ hd
  obtain ⟨f,_,he⟩ := hl Y
  rw [End.evalA,End.evalA,he,Function.comp_apply,Function.comp_apply,h _ (Disjoint.mono_left hb hd)]

end
end ConformalQFT.Lattice.Mesh.Quotient
