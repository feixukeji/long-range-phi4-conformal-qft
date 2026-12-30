import ConformalPhi4.Volume.MarkBounds

/-! Transfer the initial anchored norm without a volume factor, even for
long supports admitting an anchored lift. -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Cluster Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε κ : ℝ} {A : D.Dynamics P ε}
  {X : Finset (Site a)} {f : Site a → Grid} {k : Family A} {B : Finset Blk} {y : Blk}

lemma Lift.jetBd (hx : Lift X f) (hk : Input A κ B k) (hc : Conn Adj X) :
    let Y := X.image (block 0 ∘ f)
    JetBd A.S.rg.h κ X (evalData A (values k) Y) (fieldNorm A.S.rg.h κ (values k Y)).toReal := by
  intro Y φ hp ψ hf
  have hh := h_pos A
  have hn := le_polymerNorm P.odd.pos (by norm_num : (0:ℝ) ≤ 0)
    (hx.polymer hc P.odd.pos 0) (fun V => fieldNorm A.S.rg.h κ (values k V))
  have ht : fieldNorm A.S.rg.h κ (values k Y) ≠ ⊤ := ne_top_of_le_ne_top hk.2.2.1 hn
  let R := restrictSmooth A.S.rg.σ A.S.rg.hσ Y
  have he : along (evalData A (values k) Y) φ ψ = fun t => k Y (R φ + t • R ψ) :=
    funext fun t => by rw [along,evalData,map_add,map_smul]; rfl
  rw [he,reg_lift hp hx]
  refine ⟨(k Y).smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have h := (k Y).line_bound hh (ENNReal.toReal_nonneg (a := fieldNorm A.S.rg.h κ (values k Y)))
    (κ := κ) (by rw [ENNReal.ofReal_toReal ht]; exact le_rfl) (R φ) (R ψ)
    (lifted_direction hx hh.le hf) 0
  rw [zero_smul,add_zero] at h
  exact h

theorem initial_jet_sum (hk : Input A κ B k) (hy : y ∈ B) :
    let w := initialMark a A (values k) y
    (∑ X : Finset (Site a), ENNReal.ofReal ((P.L:ℝ)^(5*X.card)) * hCost A.S.rg.h κ X (w X)) ≤
      large A 0 0 κ (values k) := by
  intro w
  let T := fun X : Finset (Site a) => Conn Adj X ∧ residue a y ∈ X ∧ ∃ f, RootedAt y X f
  let S := (univ : Finset (Finset (Site a))).filter T
  let U := {Y : Finset Blk // IsPoly P.L 0 Y ∧ y ∈ Y}
  let g := fun Y : U => polymerWeight P.L 0 Y.val * fieldNorm A.S.rg.h κ (values k Y.val)
  have ht (X : S) : T X.val := (mem_filter.mp X.property).2
  let f := fun X : S => (ht X).2.2.choose
  have hf (X : S) : RootedAt y X.val (f X) := (ht X).2.2.choose_spec
  have hl := hk.1.2 y hy
  let p : S → U := fun X => ⟨X.val.image (block 0 ∘ f X),
    (hf X).1.polymer (ht X).1 P.odd.pos 0,mem_image.mpr
      ⟨_,(ht X).2.1,Blk.ext hl.symm ((hf X).2 (ht X).2.1)⟩⟩
  have he (X : S) : project a (p X).val = X.val := (hf X).1.project_blocks _
  have hin : Function.Injective p := by
    intro X Y h
    exact Subtype.ext ((he X).symm.trans ((congrArg (fun Z : U => project a Z.val) h).trans (he Y)))
  have hp : ∑' Y : U, g Y ≤ large A 0 0 κ (values k) :=
    le_iSup (fun b : {b : Blk // b.lev = 0} =>
      ∑' Y : {Y : Finset Blk // IsPoly P.L 0 Y ∧ b.val ∈ Y},
        polymerWeight P.L 0 Y.val * fieldNorm A.S.rg.h κ (values k Y.val)) ⟨y,hl⟩
  have hu := (ENNReal.sum_le_tsum (f := g) (S.attach.image p)).trans hp
  rw [sum_image hin.injOn] at hu
  rw [← sum_subset (subset_univ S) (fun X _ hx => by
    have hn : ¬ T X := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [show w X = 0 from dif_neg hn,cost_zero,mul_zero]),← sum_attach]
  refine (sum_le_sum ?_).trans hu
  intro X _
  have hcard : (p X).val.card = X.val.card := card_image_of_injOn (fun _ hi _ hj h =>
    (hf X).1.injOn hi hj (congrArg Blk.pos h))
  unfold g
  rw [polymerWeight,hcard,zero_mul,Real.rpow_zero,one_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact ((hf X).1.jet_cost (h_pos A) κ hk.2.1.2.2
    (fun φ _ => by unfold w; rw [initialMark,dif_pos (ht X)])).1

theorem initialMark_norm (a : ℕ) [NeZero a] (hk : Input A κ B k) (hy : y ∈ B) :
    NormBound A κ (initialMark a A (values k) y) (large A 0 0 κ (values k)).toReal := by
  let w := initialMark a A (values k) y
  have hs := initialMark_supported a A (values k) y
  refine ⟨initialMark_local a hk y,hs,jetCost A.S.rg.h κ w,jetCost_supported hs _ _,
    ⟨fun _ => ENNReal.toReal_nonneg,fun i => ?_⟩,fun X => ?_⟩
  · have he := initial_jet_sum (a := a) hk hy
    have hh := weighted_real (L := P.L) (u := fun X => hCost A.S.rg.h κ X (w X))
      ENNReal.toReal_nonneg (he.trans_eq (ENNReal.ofReal_toReal hk.2.2.1).symm)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => mul_nonneg (by positivity) ENNReal.toReal_nonneg)).trans hh
  unfold jetCost w
  rw [initialMark]
  split
  · rename_i h
    exact (h.2.2.choose_spec.1.jetBd hk h.1).sharpen
  rw [cost_zero,ENNReal.toReal_zero]
  exact JetBd.zero _ _ _

end
end ConformalPhi4.Volume
