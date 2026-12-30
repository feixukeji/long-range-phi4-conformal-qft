import ConformalPhi4.Volume.LocalStep

/-! Measurability on smooth local data. This property does not impose
any norm or smoothness hypotheses on the result of a merge. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {α : Type} [MeasurableSpace α] {Z : Finset Blk} {u : α → Sm} {k : Data A}
open Reblock Extraction

def OnBlocks (Z : Finset Blk) (u : α → Sm) :=
  ∀ l ∈ Z, ∀ y ∈ cb l, Measurable fun t => (u t : E3 → ℝ) y

def Readable (A : D.Dynamics P ε) (k : Data A) :=
  ∀ (β : Type) [MeasurableSpace β] (u : β → Sm) (Z), OnBlocks Z u →
    Measurable fun t => evalData A k Z (u t)

lemma OnBlocks.read (hu : OnBlocks Z u) {l : Blk} (hl : l ∈ Z) : Reads l u :=
  fun _ hy => hu _ hl _ (cubeInterior_subset_cb _ hy)

lemma OnBlocks.fine {L : ℕ} (hu : OnBlocks Z u) (hL : Odd L) (e : ℝ) {Y : Finset Blk}
    (hy : ∀ x ∈ Y, up (L := L) x ∈ Z) :
    OnBlocks Y (fun t => down L e (u t)) :=
  fun x hx y h => measurable_const.mul (hu _ (hy x hx) _ (shrink_cb hL x ⟨y,h,rfl⟩))

lemma OnBlocks.plus (hu : OnBlocks Z u) :
    OnBlocks Z (fun t : α × Sm => t.2 + u t.1) :=
  fun l hl y hy => ((eval_meas (euclid y)).comp measurable_snd).add
    ((hu l hl y hy).comp measurable_fst)

local instance readableL2Meas (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance readableL2Borel (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

theorem readable_regular (h : ∀ Y, Regular (k Y)) : Readable A k := by
  intro β _ u Y hu
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  obtain ⟨K,hK⟩ := h Y
  simp only [evalData,← hK]
  exact K.smooth.continuous.measurable.comp (restrict_meas A.S.rg.hσ (f := u) (fun _ => hu.read))

theorem readable_step (L : ℕ) (γ : Measure Sm) [IsFiniteMeasure γ] (Λ : Finset Blk)
    (E : Blk → ℂ) (X : Finset Blk)
    {v : α → Blk → ℂ} {K : α → Finset Blk → Sm → ℂ} {p : α → Blk → Sm → ℂ}
    {F : α → Finset Blk → Blk → ℂ}
    (hv : ∀ i, Measurable fun t => v t i)
    (hk : ∀ Y, Measurable fun t : α × Sm => K t.1 Y t.2)
    (hp : ∀ i, Measurable fun t : α × Sm => p t.1 i t.2)
    (hf : ∀ i ∈ X, ∀ W, Measurable fun t => F t W i) :
    Measurable fun t => BMS.finiteStep L γ Λ (v t) (K t) (p t) (F t) E X := by
  simp only [BMS.finiteStep,Complex.exp_neg]
  refine measurable_const.mul (extract_meas _ _ _ (v := fun t => blockedWeight L (kids L Λ) (v t))
    (K := fun t => fluctStep L γ (kids L Λ) (v t) (K t) (p t))
    (F := fun t W i => Complex.exp (F t W i))
    (fun _ _ => Finset.measurable_prod _ fun i _ => hv i) ?_ (fun i hi W => (hf i hi W).cexp))
  intro Y _
  unfold fluctStep 𝒮 Extraction.act
  refine Finset.measurable_sum _ fun C _ => ?_
  by_cases ho : Ok (Tch L) C
  · simp only [wgt,if_pos ho,Pi.mul_apply,Finset.prod_apply]
    refine Measurable.mul ?_ (Finset.measurable_prod _ fun i _ => hv i)
    have hm := (Finset.measurable_prod C.toLeft fun W _ => hk W).mul
      (Finset.measurable_prod C.toRight fun i _ => hp i)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable
  simp only [wgt,if_neg ho]; exact measurable_const

local instance (priority := high) readSiteEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
variable {a : ℕ} {X : Finset (Site a)} {f : Site a → Grid} {φ : Sm}

theorem Matches.read {K : Activities (a*P.L)} (hm : Matches A K k X f)
    (hr : Readable A k) (hp : φ ∈ periodicSet a)
    (Y : Finset (Site (a*P.L))) (hy : Y.image (parent a P.L) ⊆ X) :
    Copy P.L X f (inNoise (L := P.L) ε φ K Y)
      (fun ζ => evalData A k (Y.image (lower P.L f)) (down P.L ε φ + ζ)) := by
  constructor
  · intro ζ hζ
    apply hm Y hy
    rw [Nat.cast_mul]
    exact fun x z => congrArg₂ (· + ·) (down_periodic P.odd.pos hp ε x z) (hζ x z)
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe (liftedRegion P.L X f)) inferInstance
  have ho : Measurable (observe (liftedRegion P.L X f)) := Measurable.of_comap_le le_rfl
  refine hr Sm (fun ζ => down P.L ε φ + ζ) _ ?_
  intro l hl y hy'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  exact measurable_const.add ((measurable_pi_apply (⟨euclid y,
    inside_child P.odd (hy (mem_image_of_mem _ hx)) hy'⟩ : liftedRegion P.L X f)).comp ho)

end
end ConformalPhi4.Volume
