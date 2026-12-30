import ConformalPhi4.WardBlockRotateK

/-! Root norms are invariant under a simultaneous field and site translation. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) rotNormEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
variable {w : Sequence} {b : ℝ} {Y : Finset (Site a)}

def relocate (t : Grid) (w : Sequence) : Sequence :=
  fun a _ Y φ => w a (Y.image (rot a t)) (shiftSmooth (offset t) φ)

omit [NeZero a] in
lemma rot_preimage (t : Grid) (z : Grid) (hy : reduce a z ∈ Y.image (rot a t)) :
    reduce a (z-t) ∈ Y := by
  have hh : rot a t (reduce a (z-t)) = reduce a z := by rw [rot_reduce,sub_add_cancel]
  rw [← hh] at hy
  simpa using hy

lemma relocate_local (t : Grid) (hw : Local (w a)) : Local (relocate t w a) := by
  apply local_of_parametric
  intro β _ u Y hu
  refine hw.eval (u := fun i => shiftSmooth (offset t) (u i)) ?_
  intro y hy
  obtain ⟨z,hz,h⟩ := hy
  have he : euclid (y.ofLp-offset t) ∈ region 1 Y := by
    refine ⟨_,rot_preimage t z hz,fun j => ?_⟩
    have hv := h j
    simp only [Nat.cast_one,one_mul] at hv ⊢
    change |y j - (t j:ℝ) - (↑(z j-t j):ℝ)| ≤ 1/2
    rw [Int.cast_sub,sub_sub_sub_cancel_right]; exact hv
  exact hu _ he

omit [NeZero a] in
lemma direction_rot (t : Grid) {h : ℝ} (hh : 0 ≤ h) (hf : Direction h Y ψ) :
    Direction h (Y.image (rot a t)) (shiftSmooth (offset t) ψ) := by
  refine ⟨shift_per hf.1 _,fun z hz => C2_le _ hh fun α hα y hy => ?_⟩
  rw [pa_shiftSmooth,shiftSmooth_apply]
  refine (le_C2 ψ hα ?_).trans (hf.2 _ (rot_preimage t z hz))
  exact mem_cube.mpr fun j => by
    simp only [Pi.sub_apply,offset,Int.cast_sub,sub_sub_sub_cancel_right]
    exact mem_cube.mp hy j

lemma reg_rot (hp : φ ∈ periodicSet a) (κ : ℝ) (t : Grid) :
    reg κ (Y.image (rot a t)) (shiftSmooth (offset t) φ) = reg κ Y φ := by
  rw [reg,prod_image (rot a t).injective.injOn]
  refine prod_congr rfl fun i _ => ?_
  have he : residue a (translateBlock t (sectionCell i)) = rot a t i := by
    rw [← rot_residue,section_residue]
  rw [← G_periodic (shift_per hp _) he]
  have hm (b) : qI (translateBlock t (sectionCell i)) (pa b) (shiftSmooth (offset t) φ) =
      qI (sectionCell i) (pa b) φ := by
    unfold qI
    refine translate_block_int t _ fun y _ => ?_
    rw [pa_shiftSmooth,shiftSmooth_apply,add_sub_cancel_right]
  change _ = G 6 κ φ (sectionCell i)
  simp only [G,hm]

omit [NeZero P.L] in
lemma relocate_bound (t : Grid) (hw : NormBound A P.κ (w a) b) :
    NormBound A P.κ (relocate t w a) b := by
  obtain ⟨hl,hs,k,hk,hr,hj⟩ := hw
  let e := rot a t
  have ht {X : Finset (Site a)} (hx : ¬Conn Adj X) : ¬Conn Adj (X.image e) :=
    mt (Reindex.conn e.injective (fun i _ j _ => rot_adj t i j)).mp hx
  refine ⟨relocate_local t hl,fun X hx => ?_,fun X => k (X.image e),fun X hx => hk _ (ht hx),
    ⟨fun _ => hr.nonneg _,fun i => ?_⟩,fun X φ hp ψ hf => ?_⟩
  · funext φ; exact congrFun (hs _ (ht hx)) _
  · have h := hr.bound (e i)
    have he := rot_filter t univ.powerset i
    rw [rot_pow] at he
    unfold rootSum at *
    rw [show e = rot a t from rfl,he,sum_image (image_injective (rot a t).injective).injOn] at h
    simp only [card_image_of_injective _ (rot a t).injective] at h
    exact h
  have h := hj _ _ (shift_per hp (offset t)) _ (direction_rot t (h_pos A).le hf)
  rw [reg_rot hp] at h
  exact h

end
end ConformalPhi4.Volume
