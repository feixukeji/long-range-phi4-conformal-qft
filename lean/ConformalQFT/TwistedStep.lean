import ConformalQFT.TwistedLocal

/-! Exact integration of a torus slice, with or without an insertion,
and its representation on a lifted patch of the ordinary block lattice. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS
open Volume (Adj Lift reduce parent localRing Pol Slice Z Marked small adj_refl adj_symm
  parent_adj parent_surjective upper lower project gas_vacuum gas_sub gas_add At)
open Polymer Reblock Extraction Cluster Ins Classical
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false

local instance (priority := high) siteEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {γ : Measure Sm}
    {t : Slice a L} {U W : Pol (a*L) (Sm → ℂ)}
    (hL : 1 < L)
    (E : Fluct (Adj (a := a)) (Pi.constRingHom Sm ℂ) (fun f => ∫ φ, f φ ∂γ)
      (fun f => Integrable f γ) (localRing L))
    (hp : ∀ i, t.p i ∈ localRing L {parent a L i})

include E in
lemma integrable_slice (h : t.Admissible γ U) : Integrable (Z t.fine U) γ := by
  unfold Z gasOn
  refine E.int_sum _ _ fun A hA => ?_
  simp only [Slice.fine,prod_add,sum_mul]
  refine E.int_sum _ _ fun R _ => ?_
  rw [mul_assoc,mul_comm (∏ i ∈ _ \ R, t.p i),← map_prod]
  exact E.int_const _ (h.2 _ hA _ Finset.sdiff_subset)

include E hL hp in
theorem step (h : t.Admissible γ U) :
    (∫ φ, Z t.fine U φ ∂γ) = t.total * Z t.coarse (t.output γ U) := by
  have he : (univ : Finset (Volume.Site (a*L))).image (parent a L) = univ :=
    image_univ_of_surjective parent_surjective
  have eq := rg_step (q := parent a L) (T := Adj) (T' := Adj)
    adj_refl (fun _ _ => adj_symm) (fun _ _ => adj_symm) (fun _ _ => parent_adj hL)
    E t.v h.1 hp univ h.2 (f := t.factor) (fi := fun X i => (t.factor X i)⁻¹)
    (fun X i => mul_inv_cancel₀ (Complex.exp_ne_zero _)) (S := small a)
    (fun _ hX => (mem_filter.mp hX).2.1.1) (fun X _ => by erw [he]; exact subset_univ X)
  erw [he] at eq
  exact eq.trans (gas_vacuum adj_refl _ _ t.vac t.vac_ne _)

include E hL hp in
theorem step_marked (h : t.Admissible γ U) (h' : t.Admissible γ (U+W))
    {x : Volume.Site (a*L)} (hw : At x W) :
    (∫ φ, Marked t.fine U W φ ∂γ) =
      t.total * Marked t.coarse (t.output γ U) (t.linear γ U W) := by
  have he : Marked t.fine U W = Z t.fine (U+W) - Z t.fine U := by
    rw [Z,Z,gas_add adj_refl (fun _ _ => adj_symm) _ _ _ hw,add_sub_cancel_left]; rfl
  rw [he,Pi.sub_def,integral_sub (integrable_slice E h') (integrable_slice E h),
    step hL E hp h',step hL E hp h,← mul_sub]
  exact congrArg (t.total * ·) (gas_sub adj_refl (fun _ _ => adj_symm) _ _ (t.linear_at γ U hw))

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {s : ℝ}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Set.Ioc (3/4:ℝ) (4/5)) (ha : Odd a) (ho : Odd L)
    (hl : 43 ≤ L) (hsize : 29 ≤ a)
    {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid} (hx : Lift X f)

include hB hF hl hsize hx in
theorem integrated (k : ℕ) {p : Volume.Site (a*L) → Sm → ℂ}
    (hk : ∀ Y, Y.image (parent a L) ⊆ X → SignedCopy L X f (U Y) (W Y))
    (hp : ∀ i, parent a L i ∈ X → SignedCopy L X f (t.p i) (p i))
    (Y : Finset (Volume.Site a)) (hy : Y ⊆ X) :
    t.integrated (boxNoise hs F s ha ho k) U Y =
      ({t with p := p} : Slice a L).integrated
        (noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k) W Y := by
  unfold Slice.integrated 𝒮 Extraction.act
  refine sum_congr rfl fun A hA => ?_
  have ht := (mem_filter.mp hA).2
  have hk' (V) (hv : V ∈ A.toLeft) : SignedCopy L X f (U V) (W V) := by
    apply hk
    intro z hz
    apply hy
    rw [← ht]
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hv,hz⟩
  have hp' (i) (hi : i ∈ A.toRight) : SignedCopy L X f (t.p i) (p i) := by
    apply hp
    apply hy
    rw [← ht]
    exact mem_biUnion.mpr ⟨_,mem_toRight.mp hi,mem_singleton_self _⟩
  have eq := signed_average hs hB hF hn he ha ho hl (by omega) k hx
    ((SignedCopy.prod _ hk').mul (SignedCopy.prod _ hp'))
  rw [wgt,wgt]
  split
  · exact congrArg (· * _) eq
  · rfl

include hB hF hl hsize hx in
theorem on_blocks (k : ℕ) {p : Volume.Site (a*L) → Sm → ℂ}
    (hk : ∀ Y, Y.image (parent a L) ⊆ X → SignedCopy L X f (U Y) (W Y))
    (hp : ∀ i, parent a L i ∈ X → SignedCopy L X f (t.p i) (p i)) :
    t.output (boxNoise hs F s ha ho k) U X =
      ({t with p := p} : Slice a L).onBlocks
        (noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k) W (X.image (upper f)) := by
  obtain ⟨hf,he'⟩ := hx.extend
  have hu : X.image (upper f) = X.image (upper (Volume.extend X f)) := by
    exact image_congr fun x h => by simp [upper,Volume.extend,show x ∈ X from h]
  rw [hu,Slice.onBlocks_eq _ _ _ hf he' hsize ho (by omega)]
  unfold Slice.output
  exact congrArg (_ * ·) (Volume.extr_subset
    (integrated hs hB hF hn he ha ho hl hsize hx k hk hp))

include hB hF hl hsize hx in
theorem block_formula (k : ℕ) (H : Finset Tiling.Blk → Sm → ℂ) (r : Tiling.Blk → Sm → ℂ)
    (hk : ∀ Y, Y.image (parent a L) ⊆ X → SignedCopy L X f (U Y) (H (Y.image (lower L f))))
    (hp : ∀ i, parent a L i ∈ X → SignedCopy L X f (t.p i) (r (lower L f i))) :
    t.output (boxNoise hs F s ha ho k) U X =
      finiteStep L (noise hs hn he (by exact_mod_cast ho.pos : (1:ℝ) ≤ L) k)
        (Tiling.nb (X.image (upper f))) t.blockV H r t.blockF t.blockE (X.image (upper f)) := by
  rw [on_blocks hs hB hF hn he ha ho hl hsize hx k
    (W := H ∘ image (lower L f)) (p := r ∘ lower L f) hk hp]
  unfold Slice.onBlocks
  refine Volume.finiteStep_local ho (Volume.upper_level _ _) _ _ _ ?_ ?_
  · intro Y hy
    change H ((project (a*L) Y).image (lower L f)) = H Y
    rw [hx.lower_project ho hy]
  · intro i hi
    change r (lower L f (Volume.residue (a*L) i)) = r i
    rw [hx.lower_residue ho hi]

end
end ConformalQFT.Lattice.Mesh.Quotient
