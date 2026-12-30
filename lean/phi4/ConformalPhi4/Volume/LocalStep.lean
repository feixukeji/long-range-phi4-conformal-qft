import ConformalPhi4.Volume.LocalOutput
import ConformalPhi4.Volume.MarkedRecursion

/-! Parameter measurability in B9 and B11. The support identities in
the two sums give locality for the whole finite-volume iteration. -/
open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Reblock Extraction Polymer Classical

local instance (priority := high) localStepEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] [NeZero L] {X : Finset (Site a)}
  {α : Type*} [MeasurableSpace α] {s : α → Slice a L} {K : α → Activities (a*L)}
  {γ : Measure Sm} [IsFiniteMeasure γ]

theorem integrated_meas
    (hv : ∀ i, parent a L i ∈ X → Measurable fun t => (s t).v i)
    (hp : ∀ i, parent a L i ∈ X → Measurable fun t : α × Sm => (s t.1).p i t.2)
    (hk : ∀ Y, Y.image (parent a L) ⊆ X → Measurable fun t : α × Sm => K t.1 Y t.2)
    {Y : Finset (Site a)} (hy : Y ⊆ X) :
    Measurable fun t => (s t).integrated γ (K t) Y := by
  unfold Slice.integrated 𝒮 Extraction.act
  refine Finset.measurable_sum _ fun C hc => ?_
  have hsup := (mem_filter.mp hc).2
  have h₁ (W) (hw : W ∈ C.toLeft) : W.image (parent a L) ⊆ X := by
    intro i hi
    apply hy
    rw [← hsup]
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hw,hi⟩
  have h₂ (i) (hi : i ∈ C.toRight) : parent a L i ∈ X := by
    apply hy
    rw [← hsup]
    exact mem_biUnion.mpr ⟨_,mem_toRight.mp hi,mem_singleton_self _⟩
  by_cases ho : Ok Adj C
  · simp only [wgt,if_pos ho,Pi.mul_apply,Finset.prod_apply]
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun i hi => hv _ ?_)
    · have hm := (Finset.measurable_prod C.toLeft fun W hw => hk W (h₁ W hw)).mul
        (Finset.measurable_prod C.toRight fun i hi => hp i (h₂ i hi))
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
    · apply hy
      rw [← hsup]
      exact (mem_filter.mp (mem_sdiff.mp hi).1).2
  simp only [wgt,if_neg ho]; exact measurable_const

theorem extract_meas {i : Type} {T : i → i → Prop}
    (Λ : Finset i) (S : Finset (Finset i)) (X : Finset i)
    {v : α → i → ℂ} {K : α → Finset i → ℂ} {F : α → Finset i → i → ℂ}
    (hv : ∀ i ∈ X, Measurable fun t => v t i)
    (hk : ∀ Y ⊆ X, Measurable fun t => K t Y)
    (hf : ∀ i ∈ X, ∀ W, Measurable fun t => F t W i) :
    Measurable fun t => extr T Λ (v t) (K t) (F t) (fun W i => (F t W i)⁻¹) S X := by
  have h₁ (Y) (hy : Y ⊆ X) : Measurable fun t => Kt T (v t) (K t) (F t) S Y := by
    unfold Kt
    refine (hk Y hy).sub ((Finset.measurable_prod _ fun i hi => hv i (hy hi)).mul ?_)
    unfold Jp Extraction.act
    refine Finset.measurable_sum _ fun C hc => Finset.measurable_prod _ fun W hw =>
      Measurable.sub (Finset.measurable_prod _ fun i hi => hf i (hy ?_) W) measurable_const
    rw [← (mem_filter.mp hc).2]
    exact mem_biUnion.mpr ⟨W,hw,hi⟩
  unfold extr Extraction.act
  refine Finset.measurable_sum _ fun C hc => ?_
  have hs := (mem_filter.mp hc).2
  by_cases ho : Valid T C
  · simp only [term,if_pos ho]
    refine Measurable.mul (Measurable.mul (Finset.measurable_prod _ fun i hi => ?_)
      (Finset.measurable_prod _ fun Y hy => h₁ Y ?_))
      (Finset.measurable_prod _ fun W hw => ?_)
    · have hx : i ∈ X := hs ▸ (mem_sdiff.mp hi).1
      exact (hv i hx).mul (Finset.measurable_prod _ fun W _ => hf i hx W)
    · intro i hi
      rw [← hs]
      exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hy,hi⟩
    · refine Measurable.sub (Finset.measurable_prod _ fun i hi => (hf i ?_ W).inv) measurable_const
      rw [← hs]
      exact mem_biUnion.mpr ⟨_,mem_toRight.mp hw,(mem_sdiff.mp hi).1⟩
  simp only [term,if_neg ho]; exact measurable_const

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) [NeZero P.L]

theorem actual_meas {u : α → Sm} (hu : Sees u X) {k : α → Activities (a*P.L)}
    (hk : ∀ Y, Y.image (parent a P.L) ⊆ X → Measurable fun t : α × Sm => k t.1 Y t.2) :
    Measurable fun t => (actual a A g m n (u t)).output γ (k t) X := by
  let b := fun t => actual a A g m n (u t)
  have hv (i) (hi : i ∈ X) : Measurable fun t => (b t).grouped i :=
    Finset.measurable_prod _ fun x hx => hu.v A g m n ((mem_filter.mp hx).2.symm ▸ hi)
  have ha : Measurable fun t => ∏ i ∈ X, (b t).vac i := by
    simp only [b,Slice.vac,actual,Slice.initial]
    exact measurable_const
  refine ha.inv.mul (extract_meas (T := Adj) univ (small a) X (F := fun t => (b t).factor)
    (K := fun t => (b t).integrated γ (k t)) hv ?_ (fun _ hi W => hu.factor A g m n hi W))
  exact fun _ hy => integrated_meas (s := b) (fun _ hi => hu.v A g m n hi)
    (fun _ hi => hu.p A g m n hi) hk hy

omit [NeZero a] in
theorem local_of_parametric (K : Activities a)
    (h : ∀ (β : Type) [MeasurableSpace β] (u : β → Sm) (X), Sees u X →
      Measurable fun t => K X (u t)) : Local K := by
  rw [local_iff]
  intro X
  exact @h Sm (MeasurableSpace.comap (observe (region 1 X)) inferInstance) id X (sees_self X)

theorem torusK_local : Local (torusK A g m n a) := by
  induction n generalizing a with
  | zero => intro Y; rw [torusK]; exact Subring.zero_mem _
  | succ n ih =>
    apply local_of_parametric
    intro β _ u Y hu
    rw [torusK]
    have := (lawAt_spec A a).1
    exact actual_meas A g m n hu
      (k := fun t => inNoise (L := P.L) ε (u t) (torusK A g m n (a*P.L)))
      (fun W hw => ih.eval (hu.down_add P.odd ε hw))

theorem torusK_inNoise (φ : Sm) (Y : Finset (Site (a*P.L))) :
    inNoise (L := P.L) ε φ (torusK A g m n (a*P.L)) Y ∈
      localRing P.L (Y.image (parent a P.L)) :=
  (torusK_local A g m n).noise P.odd ε φ Y

end
end ConformalPhi4.Volume
