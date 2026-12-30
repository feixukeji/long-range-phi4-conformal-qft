import ConformalQFT.MeshMirror
import ConformalQFT.MeshStep

/-! Coordinate reflection through the mesh step. The noise change of
variables uses only preservation of the measure. In the extraction,
the mixed coefficient and the reflected derivative carry the same sign. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical BMS.Mirror
open private mem_sites_mirror siteBlock_mirror from ConformalQFT.MeshMirror
open private up_index from ConformalQFT.MeshChildren
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable {L H σ : ℕ} {hσ : 2 ≤ σ} {i : Fin 3} {P : Measure Sm}
    {X Y Z : Finset Blk} {l : Blk}

open Reblock in
private lemma reflect_fluct (ho : Odd L) (ht : MeasurePreserving (reflectSmooth i) P P)
    (Λ : Finset Blk) {v v' : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {p p' : Blk → Sm → ℂ}
    (hv : ∀ x, v' (reflectBlock i x) = v x)
    (hK : ∀ X ζ, K' (Mirror.mirror i X) (reflectSmooth i ζ) = K X ζ)
    (hp : ∀ x ζ, p' (reflectBlock i x) (reflectSmooth i ζ) = p x ζ) (Z : Finset Blk) :
    fluctStep L P (Mirror.mirror i Λ) v' K' p' (Mirror.mirror i Z) = fluctStep L P Λ v K p Z := by
  have hi (ζ : Sm) : reflectSmooth i (reflectSmooth i ζ) = ζ := by ext x; simp
  let e : Sm ≃ᵐ Sm := ⟨⟨reflectSmooth i, reflectSmooth i, hi, hi⟩, ht.measurable, ht.measurable⟩
  have change_noise (f : Sm → ℂ) : (∫ ζ, f ζ ∂P) = ∫ ζ, f (reflectSmooth i ζ) ∂P :=
    (ht.integral_comp e.measurableEmbedding f).symm
  unfold fluctStep
  rw [fluct_map ho, show v' ∘ reflectBlock i = v from funext hv]
  unfold 𝒮 Extraction.act
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold wgt
  split_ifs
  · dsimp only
    rw [change_noise]
    simp only [Pi.mul_apply, Finset.prod_apply, Function.comp_apply, hK, hp]
  · rfl

private lemma reflect_finite (ho : Odd L) (ht : MeasurePreserving (reflectSmooth i) P P)
    (A : Finset Blk) {v v' E : Blk → ℂ} {K K' : Finset Blk → Sm → ℂ} {p p' : Blk → Sm → ℂ}
    {F F' : Finset Blk → Blk → ℂ}
    (hv : ∀ x, v' (reflectBlock i x) = v x)
    (hK : ∀ X ζ, K' (Mirror.mirror i X) (reflectSmooth i ζ) = K X ζ)
    (hp : ∀ x ζ, p' (reflectBlock i x) (reflectSmooth i ζ) = p x ζ)
    (hF : ∀ W l, F' (Mirror.mirror i W) (reflectBlock i l) = F W l)
    (hE : ∀ l, E (reflectBlock i l) = E l) (Z : Finset Blk) :
    finiteStep L P (Mirror.mirror i A) v' K' p' F' E (Mirror.mirror i Z) =
      finiteStep L P A v K p F E Z := by
  have hv' : blockedWeight L (Mirror.mirror i (kids L A)) v' ∘ reflectBlock i =
      blockedWeight L (kids L A) v := by
    funext l
    rw [Function.comp_apply, blockedWeight, blockedWeight, filter_parent ho, map_wt,
      show v' ∘ reflectBlock i = v from funext hv]
  have hj : fluctStep L P (Mirror.mirror i (kids L A)) v' K' p' ∘ Mirror.mirror i =
      fluctStep L P (kids L A) v K p := funext (reflect_fluct ho ht _ hv hK hp)
  simp only [finiteStep]
  rw [kids_map ho, map_up ho, smA_map, extr_map, hv', hj, Finset.prod_image (Mirror.inj i).injOn]
  unfold Mirror.pull
  simp only [Function.comp_def, hF, hE]

private lemma average_reflect (H : ℕ) (i : Fin 3) (l : Blk) {f g : Site → ℂ}
    (he : ∀ z ∈ sites H l.pos, f (reflectSite i z) = g z) :
    (∑ z ∈ sites H (reflectBlock i l).pos, f z) / (H:ℂ)^3 =
      (∑ z ∈ sites H l.pos, g z) / (H:ℂ)^3 := by
  refine congrArg (· / (H:ℂ)^3) (Eq.symm ?_)
  exact Finset.sum_bijective (reflectSite i) (reflectSite_involutive i).bijective
    (fun z => (mem_sites_mirror i l z).symm) (fun z hz => (he z hz).symm)

private lemma row_reflect (hH : Odd H) (i : Fin 3) (j : ℕ) {v : Site → ℝ}
    (hv : ∀ z, v (reflectSite i z) = v z) (W : Finset Blk) (x : Site) :
    rowIntegral H j v (Mirror.mirror i W) (reflectSite i x) = rowIntegral H j v W x := by
  unfold rowIntegral
  refine congrArg (· / (H:ℝ)^3) (Eq.symm ?_)
  refine Finset.sum_bijective (reflectSite i) (reflectSite_involutive i).bijective ?_ ?_
  · intro y
    have he : pairSupport H j (reflectSite i x, reflectSite i y) =
        Mirror.mirror i (pairSupport H j (x,y)) := by
      simp only [pairSupport, siteBlock_mirror hH, Mirror.mirror, Finset.image_insert,
        Finset.image_singleton]
    rw [row_mem hH, row_mem hH, pairs_mem hH, pairs_mem hH, he, (Mirror.injX i).eq_iff]
  · intro y _
    rw [← reflectSite_sub, hv]

private lemma qVacuum_reflect (hH : Odd H) (i : Fin 3) {v : ℕ → Site → ℝ}
    (hv : ∀ j z, v j (reflectSite i z) = v j z) (g : ℂ) (W : Finset Blk) (l : Blk) :
    qVacuum H v g (Mirror.mirror i W) (reflectBlock i l) = qVacuum H v g W l := by
  unfold qVacuum
  refine average_reflect H i l fun z _ => ?_
  rw [row_reflect hH i _ (hv 4)]
  rfl

private lemma rVacuum_reflect (ho : Odd L) (i : Fin 3) {a : Coefficients}
    (ha : ∀ X, IsPoly L 0 X → JetRule i (a X) (a (Mirror.mirror i X)))
    (b : ℝ) (W : Finset Blk) (l : Blk) :
    rVacuum L b (Mirror.mirror i W) (reflectBlock i l) a = rVacuum L b W l a := by
  rw [rVacuum, rVacuum, clos_map ho, Finset.sum_image (injX i).injOn]
  refine Finset.sum_congr rfl fun X hx => ?_
  obtain ⟨h₀, h₁, h₅, _⟩ := ha X (Finset.mem_filter.mp hx).2.1
  rw [filter_parent ho, Finset.sum_image (Mirror.inj i).injOn]
  simp only [wickConstant, h₀, h₁, h₅]

private lemma matched_trace (hH : Odd H) {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ Y}
    (h : Rel i φ ψ) (hy : Y = Mirror.mirror i X) (x : X) (y : Y)
    (he : y.val = reflectBlock i x.val) (a : Spatial.Low) {z : Site} (hz : z ∈ sites H x.val.pos) :
    fieldTrace ψ y a (point H (reflectSite i z)).ofLp =
      (-1:ℝ)^(a.val i) * fieldTrace φ x a (point H z).ofLp := by
  subst Y
  exact trace_mirror hH h x y he a hz

section Blocks
variable {φ : BMS.Field σ hσ {l}} {ψ : BMS.Field σ hσ {reflectBlock i l}}

private lemma block_traces (hH : Odd H) (h : Rel i φ ψ) {z : Site} (hz : z ∈ sites H l.pos) :
    blockValue ψ (point H (reflectSite i z)).ofLp = blockValue φ (point H z).ofLp ∧
    ∀ j, blockPartial ψ j (point H (reflectSite i z)).ofLp =
      if j = i then -blockPartial φ j (point H z).ofLp else blockPartial φ j (point H z).ofLp := by
  have ht (a : Spatial.Low) := matched_trace hH h (Finset.image_singleton ..).symm
    ⟨l, Finset.mem_singleton_self _⟩ ⟨_, Finset.mem_singleton_self _⟩ rfl a hz
  constructor
  · simpa only [blockValue, zeroIndex, Pi.zero_apply, pow_zero, one_mul] using ht (zeroIndex 2)
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [blockPartial, Spatial.first, Pi.single_eq_same, pow_one, neg_one_mul, if_true]
        using ht (Spatial.first i)
    · simpa only [blockPartial, Spatial.first, Pi.single_eq_of_ne (Ne.symm hj), pow_zero,
        one_mul, if_neg hj] using ht (Spatial.first j)

private lemma extractQ_reflect (hH : Odd H) (h : Rel i φ ψ) {v : ℕ → Site → ℝ}
    (hv : ∀ j z, v j (reflectSite i z) = v j z) (g : ℂ) (b : ℝ) (W : Finset Blk) :
    meshExtractQ H v g b (Mirror.mirror i W) ψ = meshExtractQ H v g b W φ := by
  rw [meshExtractQ, meshExtractQ, qVacuum_reflect hH i hv]
  refine congrArg (· + _) (average_reflect H i l fun z hz => ?_)
  rw [row_reflect hH i _ (hv 2), row_reflect hH i _ (hv 3), (block_traces hH h hz).1]
  rfl

private lemma extractR_reflect (hH : Odd H) (ho : Odd L) (h : Rel i φ ψ) {a : Coefficients}
    (ha : ∀ X, IsPoly L 0 X → JetRule i (a X) (a (Mirror.mirror i X))) (d : ℝ) (W : Finset Blk) :
    meshExtractR H L d (Mirror.mirror i W) a ψ = meshExtractR H L d W a φ := by
  rw [meshExtractR, meshExtractR, clos_map ho, Finset.sum_image (injX i).injOn]
  refine Finset.sum_congr rfl fun X hx => ?_
  have hj := ha X (Finset.mem_filter.mp hx).2.1
  rw [filter_parent ho, Finset.sum_image (Mirror.inj i).injOn]
  refine Finset.sum_congr rfl fun x hm => average_reflect H i x fun z hz => ?_
  have hparent : z ∈ sites (H*L) l.pos := by
    rw [mem_sites_iff_index (hH.mul ho), blockIndex_mul ho hH, (mem_sites_iff_index hH _ _).mp hz,
      ← up_index, (Finset.mem_filter.mp hm).2]
  obtain ⟨hv, hp⟩ := block_traces (hH.mul ho) h hparent
  simp only [extractionValue, hv]
  refine hj.polynomial _ _ _ fun j => ?_
  rw [hp j]
  split <;> simp

end Blocks

private lemma matched_potential (hH : Odd H) {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ Y}
    (h : Rel i φ ψ) (hy : Y = Mirror.mirror i X) (g m : ℂ) (b : ℝ) :
    meshPotential H ∅ g m b ψ = meshPotential H ∅ g m b φ := by
  subst Y
  exact potential_mirror hH h g m b

private lemma pulled_rel (ho : Odd L) {φ : BMS.Field σ hσ Z} {ψ : BMS.Field σ hσ (Mirror.mirror i Z)}
    (h : Rel i φ ψ) (d : ℝ) {x : Blk} (hx : up (L := L) x ∈ Z)
    (hy : up (L := L) (reflectBlock i x) ∈ Mirror.mirror i Z) :
    Rel i (Mesh.Step.pull ho d φ hx) (Mesh.Step.pull ho d ψ hy) := by
  unfold Mesh.Step.pull
  exact h.shrink ho d _ _

private lemma activity_reflect (hH : Odd H) {u : Input σ hσ} (hs : SupportedOnPolymers L 0 u.R)
    (hu : RemainderSymmetry L 0 u.R) (hw : ∀ p z, u.w p (reflectSite i z) = u.w p z)
    {C : Site → ℝ} (hc : ∀ z, C (reflectSite i z) = C z)
    {φ : BMS.Field σ hσ X} {ψ : BMS.Field σ hσ (Mirror.mirror i X)} (h : Rel i φ ψ) :
    u.activity H L 0 C (Mirror.mirror i X) ψ = u.activity H L 0 C X φ := by
  have hr : u.R (Mirror.mirror i X) ψ = u.R X φ := by
    by_cases hx : IsPoly L 0 X
    · exact hu.reflection X hx i φ ψ h.related
    rw [hs X hx, hs _ (mt (Mirror.poly i).mp hx)]
  rw [Input.activity, Input.activity, Q.weighted, Q.weighted,
    q_mirror hH h 0 _ _ _ hc hw, potential_mirror hH h, hr]

private lemma path_reflect (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ)
    (ht : MeasurePreserving (reflectSmooth i) P P) (u : Input σ hσ)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (hw : ∀ p z, u.w p (reflectSite i z) = u.w p z)
    (ha : ∀ b : ℝ, ∀ X, IsPoly L 0 X → JetRule i (probes u P b X) (probes u P b (Mirror.mirror i X)))
    (hz : IsPoly L 1 Z) {φ : BMS.Field σ hσ Z} {ψ : BMS.Field σ hσ (Mirror.mirror i Z)}
    (h : Rel i φ ψ) :
    Mesh.Step.path F s ho k P u 1 (Mirror.mirror i Z) ψ = Mesh.Step.path F s ho k P u 1 Z φ := by
  let d := (3-2*s)/2
  let c := Shell.covariance F s d L (k+1) 0
  let b := (L:ℝ)^(-(2*d))*c
  have hH : Odd (L^k) := ho.pow
  have hc (z) : Shell.covariance F s d L k (reflectSite i z) = Shell.covariance F s d L k z :=
    block_reflect ..
  have hv (j z) : added F s L k j (reflectSite i z) = added F s L k j z := by
    simp only [added, Shell.covariance, block_reflect]
  simp only [Mesh.Step.path, if_pos hz, if_pos ((Mirror.poly i).mpr hz), nb_map,
    Mesh.Step.counter_one, Mesh.Step.vacuum_one]
  refine reflect_finite ho ht _ ?_ ?_ ?_ ?_ ?_ _
  · intro x
    unfold Mesh.Step.omitted
    by_cases hx : up (L := L) x ∈ Z
    · have hy := (mem_parent ho i x Z).mpr hx
      rw [dif_pos hy, dif_pos hx, matched_potential hH (pulled_rel ho h d hx hy)
        (Finset.image_singleton ..).symm]
    · rw [dif_neg (mt (mem_parent ho i x Z).mp hx), dif_neg hx]
  · intro X ζ
    unfold Mesh.Step.factorK
    have he : (∀ x ∈ Mirror.mirror i X, up (L := L) x ∈ Mirror.mirror i Z) ↔
        ∀ x ∈ X, up (L := L) x ∈ Z := by
      simp only [Mirror.mirror, Finset.forall_mem_image, mem_parent ho i]
    by_cases hx : ∀ x ∈ X, up (L := L) x ∈ Z
    · rw [dif_pos (he.mpr hx), dif_pos hx, double_one, double_one]
      exact activity_reflect hH hs hu hw hc
        ((Rel.smooth i _ _ ζ).add (h.shrink ho d hx (he.mpr hx)))
    · rw [dif_neg (mt he.mp hx), dif_neg hx]
  · intro x ζ
    unfold Mesh.Step.factorP
    by_cases hx : up (L := L) x ∈ Z
    · have hy := (mem_parent ho i x Z).mpr hx
      have hr := pulled_rel ho h d hx hy
      have he : {reflectBlock i x} = Mirror.mirror i {x} := (Finset.image_singleton ..).symm
      rw [dif_pos hy, dif_pos hx, single_one, single_one, localDifference, localDifference,
        matched_potential hH ((Rel.smooth i _ _ ζ).add hr) he, matched_potential hH hr he]
    · rw [dif_neg (mt (mem_parent ho i x Z).mp hx), dif_neg hx]
  · intro W l
    by_cases hl : l ∈ Z
    · have hl' := (Mirror.mem i l Z).mpr hl
      have hr := h.restrict (Finset.singleton_subset_iff.mpr hl) (Finset.singleton_subset_iff.mpr hl')
      rw [dif_pos hl', dif_pos hl, meshExtract, meshExtract,
        extractQ_reflect (hH.mul ho) hr hv, extractR_reflect hH ho hr (ha b)]
    · rw [dif_neg (mt (Mirror.mem i l Z).mp hl), dif_neg hl]
  · intro l
    rw [← sm_reflect ho.pos, Finset.sum_image (injX i).injOn]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [meshVacuum, meshVacuum, qVacuum_reflect (hH.mul ho) i hv, rVacuum_reflect ho i (ha b)]

theorem reflected_step {L σ : ℕ} {hσ : 2 ≤ σ} (F : ℝ → ℝ) (s : ℝ) (ho : Odd L) (k : ℕ)
    (P : Measure Sm) (i : Fin 3) (ht : MeasurePreserving (reflectSmooth i) P P) (u : Input σ hσ)
    (hs : SupportedOnPolymers L 0 u.R) (hu : RemainderSymmetry L 0 u.R)
    (hw : ∀ p z, u.w p (reflectSite i z) = u.w p z)
    (ha : ∀ b : ℝ, ∀ X, IsPoly L 0 X → JetRule i (probes u P b X) (probes u P b (Mirror.mirror i X)))
    (Z : Finset Blk) (hz : IsPoly L 1 Z) (φ : BMS.Field σ hσ Z)
    (ψ : BMS.Field σ hσ (Mirror.mirror i Z))
    (h : RelatedFields (reflectBlock i) (reflectE i) (fun a => (-1:ℝ)^a i) φ ψ) :
    (meshStep F s ho k P u).R (Mirror.mirror i Z) ψ = (meshStep F s ho k P u).R Z φ := by
  have hr : Rel i φ ψ := by
    rintro x ⟨y, hy⟩ rfl a
    exact h x hy a
  let d := (3-2*s)/2
  let C := Shell.covariance F s d L (k+1)
  let v := meshStep F s ho k P u
  have hc (z) : C (reflectSite i z) = C z := block_reflect ..
  have hv (p z) : v.w p (reflectSite i z) = v.w p z := by
    simp only [v, meshStep, Pi.add_apply, nextKernel, added, Shell.covariance, block_reflect,
      transferKernel, hw]
  have hH : Odd (L^k*L) := ho.pow.mul ho
  change Mesh.Step.path F s ho k P u 1 (Mirror.mirror i Z) ψ -
    Q.weighted (L^k*L) L 1 v.g v.m C v.w ψ = _
  rw [path_reflect F s ho k ht u hs hu hw ha hz hr, Q.weighted,
    q_mirror hH hr 1 v.g C v.w hc hv, potential_mirror hH hr]
  rfl

end ConformalQFT.Lattice.Mesh
