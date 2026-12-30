import ConformalPhi4.WardMirrorLine
import ConformalPhi4.WardRepresentatives

/-! The reflection submodule for both choices of marked input and the unit. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Mirror
noncomputable section
open Flow Flow.FC Tiling Cluster Polymer Reblock Extraction Step Classical
set_option maxHeartbeats 700000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Y Z : Finset Blk} {i : Fin 3}

theorem fat_map (i : Fin 3) (L : ℕ) (X B : Finset Blk) :
    Ins.fat (Tch L) (mirror i X) (mirror i B) = (Ins.fat (Tch L) X B).image (image (mirror i)) := by
  unfold Ins.fat fams
  rw [mirror,powerset_image,powerset_image,filter_image,filter_image]
  congr 1
  ext S
  simp only [mem_filter,Fam,forall_mem_image,ne_eq,(injX i).eq_iff,apart L]
  simp only [mirror,image_nonempty]

theorem unit_map (i : Fin 3) (L : ℕ) (X B Z : Finset Blk)
    {w w' : Blk → ℂ} {k k' : Finset Blk → ℂ}
    (hw : ∀ l, w' (reflectBlock i l) = w l) (hk : ∀ Y, k' (mirror i Y) = k Y) :
    Ins.unitA (Tch L) (mirror i X) w' k' (mirror i B) (mirror i Z) =
      Ins.unitA (Tch L) X w k B Z := by
  rw [Ins.unitA,Ins.unitA,fat_map,filter_image,sum_image (image_injective (injX i)).injOn]
  refine sum_congr ?_ fun S _ => ?_
  · refine filter_congr fun S _ => ?_
    rw [union_map,← image_union]
    exact (injX i).eq_iff
  · rw [union_map,sdiff,prod_image (inj i).injOn,prod_image (injX i).injOn]
    simp only [hw,hk]

theorem unit_sym (L : ℕ) (B : Finset Blk) (hb : mirror i B = B)
    {K : ∀ X, Activity σ hσ X} (hk : Symmetric i (fun X => K X))
    (g m : ℂ) (c : ℝ) :
    Symmetric i (BMS.Unit.mark L (fun _ φ => Complex.exp (-potential Set.univ g m c φ)) K B) := by
  let v := fun (l : Blk) (φ : Field σ hσ {l}) => Complex.exp (-potential Set.univ g m c φ)
  intro X φ ψ h
  have he (X) (φ : Field σ hσ X) :
      BMS.Unit.mark L v K B X φ =
        Ins.unitA (Tch L) X (BMS.Unit.cell v φ) (fun Y => readSub K Y φ) B X := by
    have ha := BMS.Unit.eval_mark (v := v) (B := B) (L := L) (K := K) φ (Subset.refl X)
    rw [BMS.Unit.eval,dif_pos (Subset.refl X)] at ha
    exact ha
  change BMS.Unit.mark L v K B _ _ = BMS.Unit.mark L v K B _ _
  rw [he,he]
  conv_lhs => arg 5; rw [← hb]
  refine unit_map _ _ _ _ _ (fun l => ?_) (fun Y => ?_)
  · by_cases hl : l ∈ X
    · have hl' := (mem i l X).mpr hl
      rw [BMS.Unit.cell,BMS.Unit.cell,dif_pos hl',dif_pos hl]
      exact congrArg (fun z => Complex.exp (-z)) ((h.restrict (singleton_subset_iff.mpr hl)
        (singleton_subset_iff.mpr hl')).match_potential (image_singleton ..).symm _ _ _)
    · rw [BMS.Unit.cell,BMS.Unit.cell,dif_neg (mt (mem i l X).mp hl),dif_neg hl]
  · by_cases hy : Y ⊆ X
    · rw [readSub,readSub,dif_pos (image_subset_image hy),dif_pos hy]
      exact hk _ _ _ (h.restrict hy (image_subset_image hy))
    · have hn : ¬ mirror i Y ⊆ mirror i X :=
        fun h => hy (fun l hl => (mem i l X).mp (h (mem_image_of_mem _ hl)))
      rw [readSub,readSub,dif_neg hn,dif_neg hy]

end
end ConformalPhi4.BMS.Mirror

open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}

theorem Operators.reflect (H : A.Critical g m) (T : Operators A g m C B k y)
    (v : A.V y) (hv : ∀ i, Mirror.Symmetric i v.val) :
    (∀ i, Mirror.Symmetric i (T.free v).val) ∧ ∀ i, Mirror.Symmetric i (T.main v).val := by
  obtain ⟨o,hf,hm⟩ := T.realize v
  have hw (i) : Mirror.Symmetric i (fun X => A.representative v X) := by
    rw [rep_eq]; exact hv i
  constructor
  · intro i
    rw [hf,o.free_eq]
    exact (Mirror.marked o.line A.local_est (H.adm k) o.bulk (rep_support v) (hw i)).relabel
  · intro i
    rw [hm,o.main_eq]
    exact (Mirror.bare o.line (hw i)).relabel

theorem Critical.unit_reflect (H : A.Critical g m)
    {R : Finset Blk} {K : Family A} (hr : ∀ i, Mirror.mirror i R = R)
    (hK : (fun X => (K X).toFun) = A.bulkInput g m k)
    {u : A.V y} (hu : u.val = BMS.Unit.mark P.L (A.physicalWeight g m k) K R) :
    ∀ i, Mirror.Symmetric i u.val := by
  intro i
  rw [hu]
  have hk : Mirror.Symmetric i (fun X => K X) := by
    rw [hK]
    exact Mirror.input i _ (H.adm k).support (H.adm k).symmetry A.J.D
  exact Mirror.unit_sym _ R (hr i) hk _ _ _

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 900000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics

theorem ShiftMap.reflect {K₂ C E : ℝ} (R : ShiftReady D P K₂ C E ε)
    (H : A.Critical g m) (T : ShiftMap A g m K₂ C E n y) (v : A.W (2*P.κ) y)
    (hv : ∀ i, Mirror.Symmetric i v.val) :
    (∀ i, Mirror.Symmetric i (T.free v).val) ∧ ∀ i, Mirror.Symmetric i (T.main.map v).val := by
  obtain ⟨_,_,hG⟩ := R.2.2.2.2.2.2.2 A
  obtain ⟨Q,hQ,⟨U⟩⟩ := H.line_at R.2.2.2.2.1 hG (by linarith [P.κp]) n v
  have hw (i) : Mirror.Symmetric i (fun X => rep v X) := by rw [rep_val]; exact hv i
  have he : values (rep v) = v.val := rep_val v
  constructor
  · intro i
    rw [T.formula,← he,oneMark_zero H U hQ (rep_poly v)]
    exact (Mirror.marked U A.local_est (H.adm n) hQ (rep_poly v) (hw i)).relabel
  · intro i
    rw [T.main.formula,← formula_relabel U]
    exact (Mirror.bare U (hw i)).relabel

end
end ConformalPhi4.Volume
