import ConformalPhi4.WardBulkLinear

/-! Linear map from the physical tangent space to the activity of a
single differentiated block. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ}
open Dichotomy
open BMS.Wick Volume EndPoint FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
variable {X : Finset Blk} {y : Blk} {n : ℕ} (hX : IsPoly P.L 0 X)
  (H : A.Critical g m) (he : ModeReady P ε) {x : A.Tangent} (hx : ‖x‖ ≤ 1/10)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
variable (hs : UnitsSmall P ε) (hy : y.lev = 0)

def markCost (A : D.Dynamics P ε) :=
  fillPrice P {Δ₀} + fillPrice P {Δ₀} + dotKPrice A

lemma markCost_pos (A : D.Dynamics P ε) : 0 < markCost A := by
  have := fill_pos P {Δ₀}
  have := dotKPrice_pos A
  unfold markCost; positivity

include H he hx hs hy in
theorem Critical.unit_ball_mark (n : ℕ) :
    ∃ z : RealAt A y, z.val.val = blockData A g m n y x ∧ Anchored.size z.val ≤ markCost A := by
  obtain ⟨k,hk⟩ := H.represents n
  have hk' : values (A := A) k = A.bulkInput g m n := hk
  obtain ⟨p,hp,h₁⟩ := unit_direction H he hk' hy hs (H.dotCell_good he hx n hy)
    (dotCell_real A g m n x)
  obtain ⟨q,hq,h₂⟩ := unit_direction H he hk' hy hs (good_empty A y) (fun _ _ => map_zero _)
  have h₃ := (share_large (H.dotK_regular n x) y).trans (H.dotK_large he hx n)
  have h₄ := share_supported (dotK_support A g m n x) (H.dotK_regular n x) y
  have ha := (dotKPrice_pos A).le
  obtain ⟨v,hv,h₅,_⟩ := real_vector ha ha h₄ (mem_singleton_self _)
    (share_real (dotK_real A g m n x) _) h₃ ((PairPlan.mixed_le he _).trans h₃)
  refine ⟨p-q+v,?_,?_⟩
  · simp only [Submodule.coe_add,Submodule.coe_sub,hp,hq,hv,blockData,cellInsertion_eq hk']
  have h₆ : fillPrice P {y} = fillPrice P {Δ₀} := by simp only [fillPrice,card_singleton]
  change Anchored.size (p.val-q.val+v.val) ≤ _
  exact (map_add_le_add _ _ _).trans (add_le_add ((map_sub_le_add _ _ _).trans
    (add_le_add (h₁.trans_eq h₆) (h₂.trans_eq h₆))) h₅)

include H he hs hy in
theorem Critical.mark_bound (n : ℕ) (x : A.Tangent) :
    ∃ z : RealAt A y, z.val.val = blockLine A g m n y x ∧
      Anchored.size z.val ≤ (10*markCost A)*‖x‖ := by
  by_cases h : x = 0
  · subst x
    refine ⟨0,?_,?_⟩
    · rw [map_zero]; rfl
    change Anchored.size (0 : A.V y) ≤ _
    rw [map_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (markCost_pos A).le) (norm_nonneg _)
  have hn := norm_pos_iff.mpr h
  let a := 10*‖x‖
  have ha : 0 < a := by unfold a; positivity
  have hu : ‖a⁻¹ • x‖ ≤ 1/10 := by
    erw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    unfold a; field_simp; exact le_rfl
  obtain ⟨v,hv,h₁⟩ := H.unit_ball_mark he hu hs hy n
  refine ⟨a • v,?_,?_⟩
  · change a • v.val.val = _
    rw [hv]
    change a • blockLine A g m n y (a⁻¹ • x) = _
    rw [← map_smul]
    exact congrArg (blockLine A g m n y) (smul_inv_smul₀ ha.ne' x)
  change Anchored.size (a • v.val) ≤ _
  rw [map_smul_eq_mul,Real.norm_of_nonneg ha.le]
  exact (mul_le_mul_of_nonneg_left h₁ ha.le).trans_eq (by unfold a; ring)

def Critical.blockMark (H : A.Critical g m) (he : ModeReady P ε) (hs : UnitsSmall P ε)
    (hy : y.lev = 0) (n : ℕ) : A.Tangent →ₗ[ℝ] RealAt A y where
  toFun x := (H.mark_bound he hs hy n x).choose
  map_add' x z := by
    apply Subtype.ext
    apply Subtype.ext
    change ((H.mark_bound he hs hy n (x+z)).choose).val.val =
      (H.mark_bound he hs hy n x).choose.val.val + (H.mark_bound he hs hy n z).choose.val.val
    exact (H.mark_bound he hs hy n (x+z)).choose_spec.1.trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (H.mark_bound he hs hy n x).choose_spec.1.symm
        (H.mark_bound he hs hy n z).choose_spec.1.symm))
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    change (H.mark_bound he hs hy n (c • x)).choose.val.val =
      c • (H.mark_bound he hs hy n x).choose.val.val
    exact (H.mark_bound he hs hy n (c • x)).choose_spec.1.trans
      ((map_smul _ _ _).trans (congrArg (c • ·) (H.mark_bound he hs hy n x).choose_spec.1.symm))

lemma Critical.blockMark_eq (H : A.Critical g m) (he : ModeReady P ε) (hs : UnitsSmall P ε)
    (hy : y.lev = 0) (n : ℕ) (x : A.Tangent) :
    (H.blockMark he hs hy n x).val.val = blockData A g m n y x ∧
    Anchored.size (H.blockMark he hs hy n x).val ≤ (10*markCost A)*‖x‖ :=
  (H.mark_bound he hs hy n x).choose_spec

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
