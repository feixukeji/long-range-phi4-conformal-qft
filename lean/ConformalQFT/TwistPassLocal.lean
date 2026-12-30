import ConformalQFT.TwistedLimitLayer
import ConformalQFT.WeakRecursion

/-! Local convergence on the actual smooth fields. A joint limit controls
the inverse image of each open set on some finite patch near each field. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600

def Loc (φ : ℕ → Sm) (ψ : Sm) : Prop :=
  ∀ X : Finset Blk, Tendsto (fun n => restrict X (φ n)) atTop (𝓝 (restrict X ψ))

def Moves {E : Type} [TopologicalSpace E] (f : ℕ → Sm → E) (g : Sm → E) : Prop :=
  ∀ (r : ℕ → ℕ), Tendsto r atTop atTop → ∀ {φ : ℕ → Sm} {ψ : Sm}, Loc φ ψ →
    Tendsto (fun n => f (r n) (φ n)) atTop (𝓝 (g ψ))

variable {φ ξ : ℕ → Sm} {ψ η : Sm} {r : ℕ → ℕ}

lemma loc_const (ψ : Sm) : Loc (fun _ => ψ) ψ := fun _ => tendsto_const_nhds

lemma Loc.comp (h : Loc φ ψ) (hr : Tendsto r atTop atTop) : Loc (φ ∘ r) ψ :=
  fun X => (h X).comp hr

lemma Loc.add (h : Loc φ ψ) (h' : Loc ξ η) : Loc (fun n => φ n + ξ n) (ψ + η) := by
  intro X
  simp only [restrict,map_add]
  exact (h X).add (h' X)

lemma Loc.down (h : Loc φ ψ) {L : ℕ} (ho : Odd L) (ε : ℝ) :
    Loc (fun i => Volume.down L ε (φ i)) (Volume.down L ε ψ) := by
  intro X
  let Z := X.image (up (L := L))
  have hx : ∀ x ∈ X, up (L := L) x ∈ Z := fun _ => Finset.mem_image_of_mem _
  have ht := ((continuous_shrinkField ho hx (scalingDimension ε)).tendsto _).comp (h Z)
  simpa only [Function.comp_def,restrict,shrinkField_restrictSmooth,Volume.down] using ht

variable {E : Type} [TopologicalSpace E] {f : ℕ → Sm → E} {g : Sm → E}

lemma Moves.comp (h : Moves f g) (hr : Tendsto r atTop atTop) : Moves (f ∘ r) g :=
  fun _ ht _ _ hφ => h _ (hr.comp ht) hφ

lemma Moves.pointwise (h : Moves f g) (ψ : Sm) :
    Tendsto (fun n => f n ψ) atTop (𝓝 (g ψ)) := h id tendsto_id (loc_const ψ)

lemma patch_mono {X Y : Finset Blk} (h : X ⊆ Y) (ψ : Sm) :
    comap (restrict Y) (𝓝 (restrict Y ψ)) ≤ comap (restrict X) (𝓝 (restrict X ψ)) := by
  apply map_le_iff_le_comap.mp
  have he : restrict X = restrictField h ∘ restrict Y := by
    funext ζ
    simp only [Function.comp_apply,restrict,restrictField_restrictSmooth]
  rw [he]
  exact ((continuous_restrictField h).tendsto _).comp tendsto_comap

private def cylinderOpen (f : ℕ → Sm → E) (O : Set E) (p : Finset Blk × ℕ) : Set (Patch p.1) :=
  interior {z | ∀ ζ, restrict p.1 ζ = z → ∀ n ≥ p.2, f n ζ ∈ O}

private def cylinderSet (f : ℕ → Sm → E) (O : Set E) (p : Finset Blk × ℕ) : Set Sm :=
  restrict p.1 ⁻¹' cylinderOpen f O p

omit [TopologicalSpace E] in
private lemma cylinder_iff (O : Set E) (p : Finset Blk × ℕ) (ζ : Sm) :
    ζ ∈ cylinderSet f O p ↔
      {x | ∀ n ≥ p.2, f n x ∈ O} ∈ comap (restrict p.1) (𝓝 (restrict p.1 ζ)) := by
  rw [cylinderSet,mem_preimage,cylinderOpen,mem_interior_iff_mem_nhds,mem_comap']
  rfl

omit [TopologicalSpace E] in
private lemma cylinder_mono (f : ℕ → Sm → E) (O : Set E) : Monotone (cylinderSet f O) := by
  intro p q hp ζ hζ
  rw [cylinder_iff] at hζ ⊢
  exact mem_of_superset (patch_mono hp.1 ζ hζ) fun _ h n hn => h n (hp.2.trans hn)

private lemma covered (h : Moves f g) {O : Set E} (ho : IsOpen O) :
    g ⁻¹' O ⊆ ⋃ p, cylinderSet f O p := by
  intro ψ hψ
  have : Countable Blk := Function.Injective.countable (f := fun x : Blk => (x.lev,x.pos))
    (fun _ _ he => Blk.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  let q := fun X : Finset Blk => comap (restrict X) (𝓝 (restrict X ψ))
  have hd : Directed (· ≥ ·) q := fun X Y =>
    ⟨X ∪ Y,patch_mono Finset.subset_union_left ψ,patch_mono Finset.subset_union_right ψ⟩
  have hl : Tendsto (fun p : ℕ × Sm => f p.1 p.2) (atTop ×ˢ iInf q) (𝓝 (g ψ)) := by
    apply Filter.tendsto_of_seq_tendsto
    intro x hx
    have hx' := tendsto_iInf.mp (tendsto_snd.comp hx)
    exact h _ (tendsto_fst.comp hx) (φ := fun n => (x n).2)
      (fun X => tendsto_comap_iff.mp (hx' X))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (hl (ho.mem_nhds hψ))
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp hs
  obtain ⟨X,hX⟩ := (mem_iInf_of_directed hd t).mp ht
  exact mem_iUnion.mpr ⟨(X,N),(cylinder_iff ..).mpr (mem_of_superset hX fun ζ hζ n hn =>
    hst (a := (n,ζ)) ⟨hN _ hn,hζ⟩)⟩

def PatchWeak (μ : ℕ → Measure Sm) (P : Measure Sm) [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure P] : Prop :=
  ∀ X, Tendsto (fun n => patchLaw X (μ n)) atTop (𝓝 (patchLaw X P))

variable {μ : ℕ → Measure Sm} {P : Measure Sm} [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure P]

lemma open_lower (hw : PatchWeak μ P) (h : Moves f g) {O : Set E} (ho : IsOpen O) :
    P (g ⁻¹' O) ≤ liminf (fun n => μ n (f n ⁻¹' O)) atTop := by
  have : Countable Blk := Function.Injective.countable (f := fun x : Blk => (x.lev,x.pos))
    (fun _ _ he => Blk.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  refine (measure_mono (covered h ho)).trans ?_
  rw [(cylinder_mono f O).measure_iUnion]
  refine iSup_le fun p => ?_
  have hv : IsOpen (cylinderOpen f O p) := isOpen_interior
  have hh := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hw p.1) hv
  simp only [patchLaw,ProbabilityMeasure.coe_mk,Measure.map_apply
    (restrictSmooth_measurable _ _ _) hv.measurableSet] at hh
  refine hh.trans (liminf_le_liminf ?_)
  filter_upwards [eventually_ge_atTop p.2] with n hn
  exact measure_mono (fun ζ hζ => (interior_subset hζ) ζ rfl n hn)

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
