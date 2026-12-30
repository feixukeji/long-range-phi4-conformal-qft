import ConformalPhi4.WardBlockRotateNorm

/-! Recentering the activity derivative is compatible with the infinite tangent. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) rotLiftEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
open MeasureTheory.Measure
open private relatedFields_shift from ConformalPhi4.BMSExtractionSymmetry

omit [NeZero L] in
lemma q_rot {σ : ℕ} (hσ : 2 ≤ σ) (hL : 1 ≤ L) (t : Grid) {X : Finset Blk}
    (hX : IsPoly L 0 X) (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels) (ψ : Sm) :
    localQ L 0 g C w (restrictSmooth σ hσ (X.image (translateBlock t))
      (shiftSmooth (offset t) ψ)) =
      localQ L 0 g C w (restrictSmooth σ hσ X ψ) := by
  let T := GridShift.back t
  let v := restrictSmooth σ hσ (X.image (translateBlock t)) (shiftSmooth (offset t) ψ)
  let u := restrictSmooth σ hσ X ψ
  have hv : fieldValue v =ᵐ[volume] fun x => fieldValue u (T x) :=
    GridShift.value (a := t) (relatedFields_shift t X ψ)
  have hf : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue v z.1 = fieldValue u (T z.1) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_fst.ae_eq hv
  have hs : ∀ᵐ z ∂(volume : Measure (E3 × E3)), fieldValue v z.2 = fieldValue u (T z.2) := by
    rw [volume_eq_prod]; exact quasiMeasurePreserving_snd.ae_eq hv
  rw [localQ,localQ,if_pos hX,if_pos (GridShift.poly hL hX t)]
  refine congrArg (g^2 * ·) ?_
  have hT : MeasurePreserving (T.prodCongr T) (volume.restrict (tX (X.image (translateBlock t))))
      (volume.restrict (tX X)) := GridShift.pair_mp t X
  rw [← hT.map_eq,integral_map_equiv]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_of_ae hs] with z h₁ h₂
  have he : T z.1 - T z.2 = z.1 - z.2 := sub_sub_sub_cancel_right _ _ _
  dsimp only [v,u] at h₁ h₂
  simp only [show (T.prodCongr T) z = (T z.1,T z.2) from rfl,h₁,h₂,he]

omit [NeZero P.L] in
theorem tangent_rot (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent)
    (t : Grid) (X : Finset Blk) (ψ : Sm) :
    evalData A (dotK A g m n x) (X.image (translateBlock t)) (shiftSmooth (offset t) ψ) =
      evalData A (dotK A g m n x) X ψ := by
  by_cases hp : IsPoly P.L 0 X
  · have he := (A.S.rg.rem_class (dotR A x)).symmetry.translation X hp t _ _
      (relatedFields_shift t X ψ)
    have hq := q_rot A.S.rg.hσ P.odd.pos t hp
    simp only [evalData,dotK,Pi.add_apply,dotQ,qChange,cellFactor,cellChange,hq,
      potential_rot]
    exact congrArg (_ + ·) he
  have hn : ¬IsPoly P.L 0 (X.image (translateBlock t)) := by
    intro h
    have hh := GridShift.poly P.odd.pos h (-t)
    have hu : translateBlock (-t) ∘ translateBlock t = id := by
      funext b
      exact Blk.ext rfl (by simp [translateBlock])
    rw [image_image,hu,image_id] at hh; exact hp hh
  rw [evalData,evalData,dotK_support _ _ _ _ _ _ hn,dotK_support _ _ _ _ _ _ hp]

omit [NeZero P.L] in
theorem DerivativeLift.relocate {w : Sequence} {n : ℕ} {x : A.Tangent}
    (hw : DerivativeLift A g m n x w) (t : Grid) :
    DerivativeLift A g m n x (Volume.relocate t w) := by
  obtain ⟨h,b,hb⟩ := hw
  refine ⟨fun X hx => ?_,b,?_⟩
  · have hy : Level (X.image (translateBlock t)) := by
      intro y hY; obtain ⟨z,hz,rfl⟩ := mem_image.mp hY; exact hx z hz
    filter_upwards [h _ hy] with a ha _ ψ hp
    have he : (project a X).image (rot a t) = project a (X.image (translateBlock t)) := by
      convert! rot_project a t X using 1; congr!
    rw [Volume.relocate,he,ha _ (shift_per hp _),tangent_rot]
  filter_upwards [hb] with a ha _ using relocate_bound (w := w) t ha

end
end ConformalPhi4.Volume
