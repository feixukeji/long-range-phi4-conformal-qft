import ConformalQFT.BridgeStepCoarse

/-! For each lifted polymer use its observed law once, on the entire
product in a term of the fluctuation integral. This comparison applies
to an arbitrary input corner. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Activities Local Supported Slice Lift Pol JetBd pCost diskRate diskRadius stepCost
  fibreLoss parent lower periodic_zero upper Copy observe liftedRegion project residue down)
open Polymer Reblock Extraction
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a] [NeZero P.L]
  (ha : 29 ≤ a) (h : A.S.rg.Adm (A.S.rg.input y)) {γ : Measure Sm}
  (law : Periodic J.D.Γ ((a:ℝ)*P.L) γ) (lift : Lifts A J a γ)
  {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid} (hx : Lift X f)

include law lift hx
omit [NeZero a] [NeZero P.L] in
lemma copy_integral {g g' : Sm → ℂ} (hg : Copy P.L X f g g') :
    (∫ ζ, g ζ ∂γ) = ∫ ζ, g' ζ ∂J.M.P := by
  refine (integral_congr_ae (f := g) (g := g') ?_).trans ?_
  · filter_upwards [law.2.2.2.2] with ζ hζ
    exact hg.1 ζ hζ
  obtain ⟨F,hF,rfl⟩ := hg.2.exists_eq_measurable_comp
  simp only [Function.comp_apply]
  rw [← integral_map (Volume.measurable_observe _).aemeasurable hF.aestronglyMeasurable,
    lift X f hx,integral_map (Volume.measurable_observe _).aemeasurable hF.aestronglyMeasurable]

section
attribute [local instance high] siteEq

lemma copy_integrated {s : Slice a P.L} {K K' : Activities (a*P.L)}
    {p : Volume.Site (a*P.L) → Sm → ℂ}
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (K' Y))
    (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (p i))
    (Z : Finset (Volume.Site a)) (hz : Z ⊆ X) :
    s.integrated γ K Z = ({s with p := p} : Slice a P.L).integrated J.M.P K' Z := by
  unfold Slice.integrated 𝒮 Extraction.act
  refine sum_congr rfl fun C hc => ?_
  have ht := (mem_filter.mp hc).2
  have hk' (Y) (hy : Y ∈ C.toLeft) : Copy P.L X f (K Y) (K' Y) := by
    apply hk
    intro z hzy
    apply hz
    rw [← ht]
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hy,hzy⟩
  have hp' (i) (hi : i ∈ C.toRight) : Copy P.L X f (s.p i) (p i) := by
    apply hp
    apply hz
    rw [← ht]
    exact mem_biUnion.mpr ⟨_,mem_toRight.mp hi,mem_singleton_self _⟩
  have he := copy_integral A J law lift hx ((Copy.prod _ hk').mul (Copy.prod _ hp'))
  rw [wgt,wgt]
  split
  · exact congrArg (· * _) he
  · rfl

include ha in
lemma copy_finite {s : Slice a P.L} {K : Activities (a*P.L)}
    (H : Finset Blk → Sm → ℂ) (r : Blk → Sm → ℂ)
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Copy P.L X f (K Y) (H (Y.image (lower P.L f))))
    (hp : ∀ i, parent a P.L i ∈ X → Copy P.L X f (s.p i) (r (lower P.L f i))) :
    s.output γ K X = BMS.finiteStep P.L J.M.P (nb (X.image (upper f)))
      s.blockV H r s.blockF s.blockE (X.image (upper f)) := by
  let s' : Slice a P.L := {s with p := r ∘ lower P.L f}
  let K' := H ∘ image (lower P.L f)
  have h₁ : s.output γ K X = s'.onBlocks J.M.P K' (X.image (upper f)) := by
    obtain ⟨hf,he⟩ := hx.extend
    have hu : X.image (upper f) = X.image (upper (Volume.extend X f)) :=
      image_congr fun x h => by simp [upper,Volume.extend,show x ∈ X from h]
    rw [hu,Slice.onBlocks_eq _ _ _ hf he ha P.odd (by exact_mod_cast P.L1)]
    unfold Slice.output
    exact congrArg (_ * ·) (Volume.extr_subset (copy_integrated A J law lift hx
      (s := s) (K' := K') (p := r ∘ lower P.L f) hk hp))
  rw [h₁]
  unfold Slice.onBlocks
  refine Volume.finiteStep_local P.odd (Volume.upper_level _ _) _ _ _ ?_ ?_
  · intro Y hy
    exact congrArg H (hx.lower_project P.odd hy)
  intro i hi
  exact congrArg r (hx.lower_residue P.odd hi)

end

omit law lift hx [NeZero a] [NeZero P.L] in
lemma difference_local (φ : Sm) (b : Blk) (ζ : Sm) :
    (layer A J y).V (down P.L ε φ + ζ) b - (layer A J y).tilde (down P.L ε φ) b =
      Volume.ordinaryP (by decide : 2 ≤ 6) (A.S.rg.gbar + y.1) y.2.1 (J.D.cov.C 0)
        ((P.L:ℝ)^(-(2*dim ε))*J.D.cov.Cp 0) (down P.L ε φ) b ζ := by
  unfold layer Mesh.Quotient.Ordinary.continuousLayer Volume.ordinaryP
  dsimp only
  rw [map_add,add_comm (restrictSmooth _ _ _ (down _ _ _)),input_g A y,input_m A y]
  rfl

include ha h in
theorem corner (hX : Cluster.Conn Volume.Adj X)
    (φ : Sm) (hp : φ ∈ DCutoff.periodicSet a) (K : Activities (a*P.L)) (H : Finset Blk → Sm → ℂ)
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Volume.Copy P.L X f (K Y) (H (Y.image (lower P.L f)))) :
    let U := Mesh.Quotient.Ordinary.continuousLayer P.L ε J.D.cov J.M.P (A.S.rg.input y)
    let η := Volume.down P.L ε φ
    let Z := X.image (Volume.upper f)
    (portion A J y a φ).output γ K X = BMS.finiteStep P.L J.M.P (nb Z) (U.tilde η) H
      (fun x ζ => U.V (η+ζ) x - U.tilde η x) (U.F φ) U.E Z := by
  intro U η Z
  have hz : IsPoly P.L 1 Z := hx.polymer hX P.odd.pos 1
  refine (copy_finite A J ha law lift hx (s := portion A J y a φ) (K := K) H
    (fun x ζ => U.V (η+ζ) x - U.tilde η x)
    (fun Y hy => hk Y (parent_subset hy)) ?_).trans ?_
  · intro i hi
    rw [show (fun ζ => U.V (η+ζ) (lower P.L f i) - U.tilde η (lower P.L f i)) = _
      from funext (difference_local A J y φ (lower P.L f i))]
    exact Volume.copy_p (NeZero.pos a) P.odd hx (Volume.down_periodic P.odd.pos hp ε)
      (by decide : 2 ≤ 6) (A.S.rg.gbar + y.1) y.2.1 _ _ i hi
  exact Volume.finiteStep_congr P.odd hz.2 (fun x _ => block_weight A J y hp x)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun l hl _ hw => extract_lift A J y ha h hp (hz.2 _ hl) hw)
    (fun l hl => vacuum_lift A J y ha h φ (hz.2 _ hl))

end
end ConformalQFT.Lattice.Bridge
