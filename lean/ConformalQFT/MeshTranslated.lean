import ConformalQFT.MeshMove
import ConformalQFT.MeshProbeSymmetry
import ConformalQFT.MeshStep

/-! Translation of the mesh step. A translation by `t` on the coarse
blocks moves the fine blocks by `stretch L t`. The change of variables
in the fluctuation integral uses only these integer translations. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Order.StepReg.Move
open ConformalPhi4.Volume Reblock
open private sites_move siteBlock_move from ConformalQFT.MeshMove
open private up_index from ConformalQFT.MeshChildren
open private probe_translate from ConformalQFT.MeshProbeSymmetry

set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

variable {L H σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {t : Site} {P : Measure Sm}

private lemma translated_integral (ht : ∀ a : Site, MeasurePreserving (shiftSmooth (offset a)) P P)
    (t : Site) (f : Sm → ℂ) :
    (∫ ζ, f ζ ∂P) = ∫ ζ, f (shiftSmooth (offset t) ζ) ∂P := by
  have inv (a : E3) (ζ : Sm) : shiftSmooth (-a) (shiftSmooth a ζ) = ζ := by
    ext y
    simp only [shiftSmooth_apply, sub_neg_eq_add, add_sub_cancel_right]
  have hm : Measurable (shiftSmooth (-offset t)) := by
    rw [show -offset t = offset (-t) by ext i; simp [offset]]
    exact (ht _).measurable
  let E : Sm ≃ᵐ Sm :=
    ⟨⟨shiftSmooth (offset t), shiftSmooth (-offset t), inv _, fun ζ => by
      simpa using inv (-offset t) ζ⟩, (ht t).measurable, hm⟩
  nth_rw 1 [← (ht t).map_eq]
  exact integral_map_equiv E _

private lemma translated_finite (ho : Odd L)
    (ht : ∀ a : Site, MeasurePreserving (shiftSmooth (offset a)) P P)
    (hX : ∀ x ∈ X, x.lev = 1) (hz : Z ⊆ X) (t : Site)
    {v v' E : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {p p' : Blk → Sm → ℂ}
    {F F' : Finset Blk → Blk → ℂ}
    (hv : ∀ x, v' (translateBlock (stretch L t) x) = v x)
    (hK : ∀ Y ζ, K' (tr (stretch L t) Y) (shiftSmooth (offset (stretch L t)) ζ) = K Y ζ)
    (hp : ∀ x ζ, p' (translateBlock (stretch L t) x) (shiftSmooth (offset (stretch L t)) ζ) = p x ζ)
    (hF : ∀ W l, F' (tr t W) (translateBlock t l) = F W l)
    (hE : ∀ l, E (translateBlock t l) = E l) :
    finiteStep L P (tr t X) v' K' p' F' E (tr t Z) = finiteStep L P X v K p F E Z := by
  have hb : blockedWeight L (kids L (tr t X)) v' ∘ translateBlock t =
      blockedWeight L (kids L X) v := by
    funext l
    rw [Function.comp_apply, blockedWeight, kids_map ho t hX, translate_fibre ho.pos]
    unfold blockedWeight Extraction.wt
    rw [Finset.prod_image (GridShift.inj _).injOn]
    exact Finset.prod_congr rfl fun _ _ => hv _
  have hs : fluctStep L P (kids L (tr t X)) v' K' p' ∘ tr t =
      fluctStep L P (kids L X) v K p := by
    funext Y
    have hf := touch ho.pos (stretch L t) (kids_level ho (i := 0) hX)
    have hc : ∀ x ∈ (kids L X).image (up (L := L)), x.lev = 1 := by
      rw [image_kids ho (i := 0) hX]
      exact hX
    rw [Function.comp_apply, kids_map ho t hX]
    unfold fluctStep
    erw [Reindex.fluct (GridShift.inj (stretch L t)) (GridShift.inj t)
      (translate_up ho.pos t) hf (touch ho.pos t hc)]
    rw [show v' ∘ translateBlock (stretch L t) = v from funext hv]
    unfold 𝒮 Extraction.act
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold wgt
    split_ifs
    · dsimp only
      rw [translated_integral ht (stretch L t)]
      simp only [tr] at hK
      simp only [Pi.mul_apply, Finset.prod_apply, Function.comp_apply, hK, hp]
    · rfl
  unfold finiteStep
  dsimp only
  rw [image_kids ho (i := 0) (level t hX), image_kids ho (i := 0) hX, extr_map ho t hX hz,
    hb, hs, Finset.prod_image (GridShift.inj t).injOn]
  unfold Reindex.pull
  simp only [tr] at hF
  simp only [hE, hF]

private lemma translated_activity (ho : Odd L) (hH : Odd H) (C : Site → ℝ) (u : Input σ hσ)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ (tr t X)} (h : Rel t φ ψ) :
    u.activity H L 0 C (tr t X) ψ = u.activity H L 0 C X φ := by
  have hr : u.R (tr t X) ψ = u.R X φ := by
    by_cases hx : IsPoly L 0 X
    · exact hu.translation X hx t φ ψ h.related
    rw [hs _ (mt (poly ho.pos t).mp hx), hs X hx]
  simp only [Input.activity, Q.weighted, q_move hH ho.pos h, potential_move hH h, hr]

private lemma translated_potential (hH : Odd H) {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ Y}
    (h : Rel t φ ψ) (he : Y = tr t X) (g m : ℂ) (c : ℝ) :
    meshPotential H ∅ g m c ψ = meshPotential H ∅ g m c φ := by
  subst Y
  exact potential_move hH h g m c

private lemma translated_pull (ho : Odd L) (d : ℝ) {φ : BMS.Field σ hσ Z}
    {ψ : BMS.Field σ hσ (tr t Z)} (h : Rel t φ ψ) (x : Blk)
    (hx : up (L := L) x ∈ Z) (hx' : up (L := L) (translateBlock (stretch L t) x) ∈ tr t Z) :
    Rel (stretch L t) (Step.pull ho d φ hx) (Step.pull ho d ψ hx') :=
  h.shrink ho d (Z := {x}) (fun _ hy => (Finset.mem_singleton.mp hy).symm ▸ hx)
    (W := {translateBlock (stretch L t) x}) (fun _ hy => (Finset.mem_singleton.mp hy).symm ▸ hx')

/-! The quadratic extraction and its vacuum term use the same translated rows. -/

private lemma translated_row (hH : Odd H) (t : Site) (i : ℕ) (v : Site → ℝ)
    (W : Finset Blk) (x : Site) :
    rowIntegral H i v (tr t W) (x + H • t) = rowIntegral H i v W x := by
  unfold rowIntegral
  refine congrArg (· / (H:ℝ)^3) ?_
  symm
  refine Finset.sum_equiv (Equiv.addRight (H • t)) ?_ ?_
  · intro y
    have hs : pairSupport H i (x + H • t, y + H • t) = tr t (pairSupport H i (x,y)) := by
      simp only [pairSupport, siteBlock_move hH, tr, Finset.image_insert, Finset.image_singleton]
    rw [row_mem hH, row_mem hH, pairs_mem hH, pairs_mem hH, Equiv.coe_addRight, hs,
      (BMS.Order.StepReg.Move.inj t).eq_iff]
  · intro y _
    rw [Equiv.coe_addRight, add_sub_add_right_eq_sub]

private lemma translated_qVacuum (hH : Odd H) (t : Site) (v : ℕ → Site → ℝ) (g : ℂ)
    (W : Finset Blk) (l : Blk) :
    qVacuum H v g (tr t W) (translateBlock t l) = qVacuum H v g W l := by
  unfold qVacuum
  refine congrArg (· / (H:ℂ)^3) ?_
  symm
  refine Finset.sum_equiv (Equiv.addRight (H • t)) (sites_move H l.pos t) fun x _ => ?_
  rw [Equiv.coe_addRight, translated_row hH]
  rfl

private lemma translated_trace (hH : Odd H) {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ Y}
    (h : Rel t φ ψ) (hY : Y = tr t X) (x : X) (y : Y) (he : y.val = translateBlock t x.val)
    (a : {a // a ∈ mi 2}) {z : Site} (hz : z ∈ sites H x.val.pos) :
    fieldTrace ψ y a (point H (z + H • t)).ofLp = fieldTrace φ x a (point H z).ofLp := by
  subst Y
  exact trace_move hH h x y he a hz

section Single
variable {l : Blk} {φ : BMS.Field σ hσ {l}} {ψ : BMS.Field σ hσ {translateBlock t l}}

private lemma translated_single_trace (hH : Odd H) (h : Rel t φ ψ)
    {z : Site} (hz : z ∈ sites H l.pos) (a : {a // a ∈ mi 2}) :
    fieldTrace ψ ⟨_, Finset.mem_singleton_self _⟩ a (point H (z + H • t)).ofLp =
      fieldTrace φ ⟨_, Finset.mem_singleton_self _⟩ a (point H z).ofLp :=
  translated_trace hH h (Finset.image_singleton ..).symm ⟨_, Finset.mem_singleton_self _⟩
    ⟨_, Finset.mem_singleton_self _⟩ rfl a hz

private lemma translated_extractQ (hH : Odd H) (h : Rel t φ ψ) (v : ℕ → Site → ℝ) (g : ℂ)
    (c : ℝ) (W : Finset Blk) :
    meshExtractQ H v g c (tr t W) ψ = meshExtractQ H v g c W φ := by
  unfold meshExtractQ
  rw [translated_qVacuum hH]
  refine congrArg (fun r : ℂ => r / (H:ℂ)^3 + qVacuum H v g W l) ?_
  symm
  refine Finset.sum_equiv (Equiv.addRight (H • t)) (sites_move H l.pos t) fun x hx => ?_
  simp only [Equiv.coe_addRight, translated_row hH, blockValue, translated_single_trace hH h hx]
  rfl

private lemma translated_extractionValue (ho : Odd L) (hH : Odd H) (h : Rel t φ ψ)
    (d : ℝ) (r : Fin 6 → ℂ) (x : Blk) (hx : up (L := L) x = l) :
    (∑ z ∈ sites H (translateBlock (stretch L t) x).pos, extractionValue H L d r ψ z) =
      ∑ z ∈ sites H x.pos, extractionValue H L d r φ z := by
  have hs : stretch L t = L • t := by
    funext j
    change t j * (L:ℤ) = L • (t j)
    rw [nsmul_eq_mul, mul_comm]
  symm
  refine Finset.sum_equiv (Equiv.addRight (H • stretch L t)) (sites_move H x.pos _) fun z hz => ?_
  have hz' : z ∈ sites (H*L) l.pos := by
    rw [mem_sites_iff_index (hH.mul ho), blockIndex_mul ho hH,
      (mem_sites_iff_index hH _ _).mp hz, ← up_index, hx]
  simp only [Equiv.coe_addRight, hs, ← mul_smul, extractionValue, blockValue, blockPartial,
    translated_single_trace (hH.mul ho) h hz']

end Single

private lemma translated_clos (ho : Odd L) (t : Site) (W : Finset Blk) (l : Blk)
    (a : Coefficients) (ha : ∀ X, IsPoly L 0 X → a (tr (stretch L t) X) = a X)
    (f g : (Fin 6 → ℂ) → Blk → ℂ)
    (he : ∀ r x, up (L := L) x = l → f r (translateBlock (stretch L t) x) = g r x) :
    (∑ Y ∈ FSp.clos L (tr t W),
      ∑ x ∈ Y.filter (fun x => up (L := L) x = translateBlock t l), f (a Y) x) =
      ∑ Y ∈ FSp.clos L W, ∑ x ∈ Y.filter (fun x => up (L := L) x = l), g (a Y) x := by
  rw [translate_clos ho, Finset.sum_image (BMS.Order.StepReg.Move.inj (stretch L t)).injOn]
  refine Finset.sum_congr rfl fun Y hY => ?_
  rw [translate_fibre ho.pos, Finset.sum_image (GridShift.inj _).injOn,
    ha Y (Finset.mem_filter.mp hY).2.1]
  exact Finset.sum_congr rfl fun x hx => he _ x (Finset.mem_filter.mp hx).2

private lemma translated_path (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ)
    (ht : ∀ a : Site, MeasurePreserving (shiftSmooth (offset a)) P P)
    (u : Input σ hσ) (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (hreg : ∀ X, IsPoly L 0 X → Continuous (u.R X)) (hz : IsPoly L 1 Z)
    {φ : BMS.Field σ hσ Z} {ψ : BMS.Field σ hσ (tr t Z)} (h : Rel t φ ψ) :
    Step.path F s ho k P u 1 (tr t Z) ψ = Step.path F s ho k P u 1 Z φ := by
  let H := L^k
  have hH : Odd H := ho.pow
  let d := (3-2*s)/2
  let c := Shell.covariance F s d L (k+1) 0
  let ct := (L:ℝ)^(-(2*d))*c
  let a := probes u P ct
  have ha (X) (hx : IsPoly L 0 X) : a (tr (stretch L t) X) = a X :=
    probe_translate hu (stretch L t) (ht _) hx (hreg _ ((poly ho.pos _).mpr hx)) u.g u.m ct
  simp only [Step.path, if_pos ((poly ho.pos t).mpr hz), if_pos hz, nb_map,
    Step.counter_one, Step.vacuum_one]
  refine translated_finite ho ht (nb_lev hz.2) (self_nb _) t ?_ ?_ ?_ ?_ ?_
  · intro x
    unfold Step.omitted
    by_cases hx : up (L := L) x ∈ Z
    · have hx' := (parent_mem ho t Z x).mpr hx
      rw [dif_pos hx', dif_pos hx, translated_potential hH (translated_pull ho d h x hx hx')
        (Finset.image_singleton ..).symm]
    · rw [dif_neg (mt (parent_mem ho t Z x).mp hx), dif_neg hx]
  · intro X ζ
    unfold Step.factorK
    have he : (∀ x ∈ tr (stretch L t) X, up (L := L) x ∈ tr t Z) ↔
        (∀ x ∈ X, up (L := L) x ∈ Z) := by
      simp only [tr, Finset.forall_mem_image, parent_mem ho]
    by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
    · rw [dif_pos (he.mpr hx), dif_pos hx, double_one, double_one]
      exact translated_activity ho hH _ u hs hu
        ((Rel.smooth _ _ _ ζ).add (h.shrink ho d hx (he.mpr hx)))
    · rw [dif_neg (mt he.mp hx), dif_neg hx]
  · intro x ζ
    unfold Step.factorP
    by_cases hx : up (L := L) x ∈ Z
    · have hx' := (parent_mem ho t Z x).mpr hx
      have hp := translated_pull ho d h x hx hx'
      have he : {translateBlock (stretch L t) x} = tr (stretch L t) {x} :=
        (Finset.image_singleton ..).symm
      rw [dif_pos hx', dif_pos hx, single_one, single_one, localDifference, localDifference,
        translated_potential hH ((Rel.smooth _ _ _ ζ).add hp) he, translated_potential hH hp he]
    · rw [dif_neg (mt (parent_mem ho t Z x).mp hx), dif_neg hx]
  · intro W l
    by_cases hl : l ∈ Z
    · have hl' := (BMS.Order.StepReg.Move.mem t l Z).mpr hl
      have hr := h.restrict (Finset.singleton_subset_iff.mpr hl) (Finset.singleton_subset_iff.mpr hl')
      rw [dif_pos hl', dif_pos hl, meshExtract, meshExtract, translated_extractQ (hH.mul ho) hr]
      refine congrArg (_ + ·) (translated_clos ho t W l a ha
        (fun r x => (∑ z ∈ sites H x.pos, extractionValue H L d r
          (restrictField (Finset.singleton_subset_iff.mpr hl') ψ) z) / (H:ℂ)^3)
        (fun r x => (∑ z ∈ sites H x.pos, extractionValue H L d r
          (restrictField (Finset.singleton_subset_iff.mpr hl) φ) z) / (H:ℂ)^3) ?_)
      exact fun r x hx => congrArg (· / (H:ℂ)^3) (translated_extractionValue ho hH hr d r x hx)
    · rw [dif_neg (mt (BMS.Order.StepReg.Move.mem t l Z).mp hl), dif_neg hl]
  · intro l
    rw [← sm_translate ho.pos, Finset.sum_image (BMS.Order.StepReg.Move.inj t).injOn]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [meshVacuum, meshVacuum, translated_qVacuum (hH.mul ho)]
    exact congrArg (_ + ·) (translated_clos ho t W l a ha
      (fun r _ => wickConstant ct r) (fun r _ => wickConstant ct r) (fun _ _ _ => rfl))

theorem translated_step {L σ : ℕ} {hσ : 2 ≤ σ} (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ)
    (P : Measure Sm) (ht : ∀ a : Site, MeasurePreserving (shiftSmooth (fun i => (a i : ℝ))) P P)
    (u : Input σ hσ) (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (hreg : ∀ X, IsPoly L 0 X → Continuous (u.R X)) (Z : Finset Blk) (hz : IsPoly L 1 Z)
    (t : Site) (φ : BMS.Field σ hσ Z) (ψ : BMS.Field σ hσ (tr t Z))
    (h : RelatedFields (translateBlock t) (fun z => z - fun i => (t i : ℝ)) (fun _ => 1) φ ψ) :
    (meshStep F s ho k P u).R (tr t Z) ψ = (meshStep F s ho k P u).R Z φ := by
  have hr : Rel t φ ψ := Rel.of_related h
  have hH : Odd (L^k*L) := ho.pow.mul ho
  simp only [meshStep, translated_path F s ho k ht u hs hu hreg hz hr, Q.weighted,
    q_move hH ho.pos hr, potential_move hH hr]

end ConformalQFT.Lattice.Mesh
