import ConformalQFT.TwistAgreeSeed

/-! The noise on a lifted patch. Local measurability is required only
of the ordinary formula. Equality of the two functions is tested on
twisted noise, a set of full measure for the finite shell. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Level Lift project block parent upper lower down children Activities
  observe liftedRegion)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local instance high] agreeEq
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation Volume.lifted

variable {a L : ℕ} {D X Y : Finset Blk} {W : Mark}

def Same {a : ℕ} (U : Activities a) (W : Mark) (X : Finset Blk) :=
  ∀ φ, twistedField a φ → U (project a X) φ = W X φ

def Descends (L : ℕ) (U : Activities (a*L)) (W : Mark) (X : Finset Blk) :=
  ∀ Y ⊆ kids L (raised X), Same U W Y

def SourceOn (D : Finset Blk) (J : Sm → ℂ) :=
  ∀ R : Set R3, (∀ z, Located D z → z ∈ R) →
    Measurable[MeasurableSpace.comap (observe R) inferInstance] J

lemma source_exp {j : Sm → ℝ} {M : ℝ} (hj : Atomic D j M) : SourceOn D (exponent j) :=
  fun _ h => hj.observe h

lemma source_error {j : Sm → ℝ} {M : ℝ} (hj : Atomic D j M) : SourceOn D (error j) :=
  fun _ h => (hj.observe h).sub measurable_const

lemma observe_mark (hw : Reads W) (hy : Level Y) (R : Set R3)
    (hr : ∀ b ∈ Y, ∀ y ∈ cb b, DCutoff.euclid y ∈ R) (ψ : Sm) :
    Measurable[MeasurableSpace.comap (observe R) inferInstance] (fun ζ => W Y (ψ+ζ)) := by
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe R) inferInstance
  have ho : Measurable (observe R) := Measurable.of_comap_le le_rfl
  refine hw Sm (fun ζ => ψ+ζ) Y hy ?_
  exact fun b hb y h => measurable_const.add
    ((measurable_pi_apply (⟨DCutoff.euclid y,hr b hb y h⟩ : R)).comp ho)

variable [NeZero a] [NeZero L] {U : Activities (a*L)} {f : Volume.Site a → Volume.Grid}
    {φ : Sm} {T : Finset (Volume.Site (a*L))}

lemma children_subset (ho : Odd L) (hh : Lift (project a X) f)
    (he : (project a X).image (block 0 ∘ f) = X)
    (ht : T.image (parent a L) ⊆ project a X) :
    T.image (lower L f) ⊆ kids L (raised X) := by
  rw [← raised_eq he,upper,← Volume.children_kids ho hh]
  exact image_mono _ fun _ hi => Volume.mem_child_chart.mpr (ht (mem_image_of_mem _ hi))

lemma mark_copy (ho : Odd L) (hl : 1 < L) (ha : 3 ≤ a)
    (hh : Lift (project a X) f) (he : (project a X).image (block 0 ∘ f) = X)
    (hu : Descends L U W X) (hw : Reads W) (hp : twistedField a φ) (ε : ℝ)
    (ht : T.image (parent a L) ⊆ project a X) :
    SignedCopy L (project a X) f (Volume.inNoise (L := L) ε φ U T)
      (fun ζ => W (T.image (lower L f)) (down L ε φ + ζ)) := by
  have hy := children_subset ho hh he ht
  constructor
  · intro ζ hz
    have hz' : twistedField (↑(a*L):ℝ) ζ := by rwa [Nat.cast_mul]
    have hm := hu _ hy _ (add_twisted (down_twisted ho.pos ε hp) hz')
    have hT : T ⊆ children L (project a X) :=
      fun _ hi => Volume.mem_child_chart.mpr (ht (mem_image_of_mem _ hi))
    have eq : project (a*L) (T.image (lower L f)) = T :=
      ((hh.children ha ho hl).mono hT).project_blocks 0
    rw [eq] at hm
    exact hm
  refine observe_mark hw (previous_level ho hy) _ ?_ _
  intro b hb y h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact Volume.inside_child ho (ht (mem_image_of_mem _ hi)) h

omit [NeZero a] [NeZero L] in
lemma plus_copy {Z : Finset (Volume.Site a)} {p p' q q' : Sm → ℂ}
    (hp : SignedCopy L Z f p p') (hq : SignedCopy L Z f q q') :
    SignedCopy L Z f (p+q) (p'+q') :=
  ⟨fun ζ hζ => congrArg₂ (· + ·) (hp.1 ζ hζ) (hq.1 ζ hζ),hp.2.add hq.2⟩

omit [NeZero a] [NeZero L] in
lemma source_copy (ho : Odd L) (hh : Lift (project a X) f)
    (he : (project a X).image (block 0 ∘ f) = X) (hd : Volume.nextRegion L D ⊆ X)
    {J : Sm → ℂ} (hj : SourceOn D J) : SignedCopy L (project a X) f J J :=
  ⟨fun _ _ => rfl,hj _ fun _ h => inside ho hh he hd h⟩

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
