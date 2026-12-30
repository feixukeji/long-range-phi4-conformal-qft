import ConformalPhi4.WardBlockRotateLift

/-! Move an arbitrary fixed anchor to the origin at the level of the full tangent gas. -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp FluctuationLaw
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
local instance (priority := high) rotateMarkEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _
variable {a L : ℕ} [NeZero a] [NeZero L] {φ ψ : Sm} {t : Grid}

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  [NeZero P.L]
variable (hc : A.Critical g m) (ha : 29 ≤ a) (hp : φ ∈ periodicSet a)

omit [NeZero P.L] in
lemma cellDirection_rot (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent)
    (y : Blk) (t : Grid) (φ : Sm) :
    cellDirection A g m k (translateBlock t y) x (shiftSmooth (offset t) φ) =
      cellDirection A g m k y x φ := by
  have h (u v : ℂ) : potential Set.univ u v (Frame.variance₀ A)
      (restrictSmooth A.S.rg.σ A.S.rg.hσ {translateBlock t y} (shiftSmooth (offset t) φ)) =
      potential Set.univ u v (Frame.variance₀ A) (restrictSmooth A.S.rg.σ A.S.rg.hσ {y} φ) := by
    have he := potential_rot t A.S.rg.hσ u v (Frame.variance₀ A) {y} φ
    rw [image_singleton] at he; exact he
  simp only [cellDirection,dotCell,cellChange,cellFactor,h]

include hp in
lemma shift_section (t : Grid) :
    shiftSmooth (offset (rep (reduce a t))) φ = shiftSmooth (offset t) φ := by
  have hr : reduce a (rep (reduce a t)-t) = 0 := by
    rw [show reduce a (rep (reduce a t)-t) = reduce a (rep (reduce a t))-reduce a t from
      funext fun _ => Int.cast_sub _ _,reduce_rep,sub_self]
  have he := offset_periodic hp hr
  have ho : offset (rep (reduce a t)-t) = offset (rep (reduce a t)) - offset t :=
    funext fun _ => Int.cast_sub _ _
  conv_rhs => rw [← he]
  ext y
  rw [shiftSmooth_apply,shiftSmooth_apply,shiftSmooth_apply,ho]
  rw [show y - offset t - (offset (rep (reduce a t)) - offset t) = y - offset (rep (reduce a t)) by abel]

include hp in
omit [NeZero P.L] in
lemma cell_section (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (x : A.Tangent) (t : Grid) :
    cellDirection A g m k (sectionCell (reduce a t)) x (shiftSmooth (offset t) φ) =
      cellDirection A g m k Δ₀ x φ := by
  have hs : sectionCell (reduce a t) = translateBlock (rep (reduce a t)) Δ₀ :=
    Blk.ext rfl (zero_add _).symm
  rw [hs,← shift_section hp t,cellDirection_rot]

include hc ha hp in
lemma tangentGas_rot (k : ℕ) (x : A.Tangent) (w : Sequence) (t : Grid) (r : ℂ) :
    tangentGas A g m k (sectionCell (reduce a t)) x w r a (shiftSmooth (offset t) φ) =
      tangentGas A g m k Δ₀ x (relocate t w) r a φ := by
  have ht : residue a (sectionCell (reduce a t)) = rot a t (residue a Δ₀) := by
    rw [section_residue]
    have hz : residue a Δ₀ = 0 := by ext; simp [residue,reduce,Δ₀]
    rw [hz]; exact (zero_add _).symm
  unfold tangentGas
  refine gas_rot t (fun i => ?_) (fun Y => ?_)
  · have he : siteWeight a A g m k (shiftSmooth (offset t) φ) (rot a t i) =
        siteWeight a A g m k φ i := bare_rot hp t _ _ _ _
    rw [BulkGas.cellPath,BulkGas.cellPath,he,ht,(rot a t).injective.eq_iff,cell_section hp]
  have hm : rot a t (residue a Δ₀) ∈ Y.image (rot a t) ↔ residue a Δ₀ ∈ Y := by simp
  simp only [BulkGas.packPath,Pi.add_apply,Pi.smul_apply,BulkGas.allot,ht,hm,
    card_image_of_injective _ (rot a t).injective,atField,torusK_rot hc ha hp,relocate]
  congr!

include hc ha hp in
theorem mark_rot (k : ℕ) (x : A.Tangent) (w : Sequence) (t : Grid) :
    density₁ a A g m k 0 (torusDerivative A g m k (sectionCell (reduce a t)) x w a)
      (shiftSmooth (offset t) φ) =
    density₁ a A g m k 0 (torusDerivative A g m k Δ₀ x (relocate t w) a) φ := by
  have hh := tangentGas_rot hc ha hp k x w t 1
  rw [tangentGas_eq,tangentGas_eq,density_rot hc ha hp,one_mul,one_mul] at hh
  exact add_left_cancel hh

end
end ConformalPhi4.Volume
