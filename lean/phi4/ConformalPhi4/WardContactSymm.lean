import ConformalPhi4.WardFillSymm
import ConformalPhi4.WardEndSingle

/-! The two orderings of the contact of units coincide on every
Sobolev field, so this switch is valid under any future integration. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}

variable (H : A.Critical g m) {Λ : Finset Blk} {r : ℕ}
variable (hε : Small P ε) (hl : Limits A g m)
variable (hx : x.lev = 0) (hy : y.lev = 0)
variable {B₀ : Finset Blk}
open Extraction

lemma double_at (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (B₀ B₁ X : Finset Blk)
    (φ : BMS.Field A.S.rg.σ A.S.rg.hσ X) :
    contact A g m k B₀ (unitMark A g m k B₁) X φ =
      Fill.doubleUnit (Tch P.L) (fun l => Complex.exp (-BMS.Unit.eval (potentialAt A g m k) φ {l}))
        (BMS.Unit.eval (A.bulkInput g m k) φ) B₀ B₁ X := by
  rw [contact,Fill.join_eq subset_rfl,Fill.doubleUnit]
  refine Fill.join_congr (fun _ _ => rfl) (fun _ _ => rfl) (fun Y hY => ?_) _
  rw [BMS.Unit.eval,dif_pos hY,unitMark]
  refine Fill.unit_congr (fun l hl => ?_) (fun Z hz => ?_) _
  · have h₀ := singleton_subset_iff.mpr hl
    rw [BMS.Unit.eval,dif_pos h₀,BMS.Unit.eval,dif_pos (h₀.trans hY)]
    rfl
  · rw [BMS.Unit.eval,dif_pos hz,BMS.Unit.eval,dif_pos (hz.trans hY)]
    rfl

theorem contact_comm (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (B₀ B₁ : Finset Blk) :
    contact A g m k B₀ (unitMark A g m k B₁) =
    contact A g m k B₁ (unitMark A g m k B₀) := by
  funext X φ
  rw [double_at,double_at]
  exact Fill.doubleUnit_comm (tch_refl P.odd.pos) (fun _ _ => tch_symm) _ _ _ _ _

include H hy in
theorem other_unit (hm : ModeReady P ε) (hu : UnitsSmall P ε)
    (hsp : D.BulkSpare P 10 ε) (k : ℕ) :
    ∃ z : RealAt A y, z.val.val = unitMark A g m k {y} ∧ Spare z.val (Spare.unitPrice P) ∧
      Anchored.even z.val = z.val := by
  obtain ⟨ha,hr,hf,_⟩ := Initial.unit_bound H hm.1.1 hu k (Wick.single_poly P.L hy)
  have he := (PairPlan.mixed_le (A := A) hm _).trans hf
  obtain ⟨z,hz,_⟩ := real_vector (fill_pos P {y}).le (fill_pos P {y}).le
    ha (mem_singleton_self y) hr hf he
  obtain ⟨K,hK⟩ := H.represents k
  have hz' := hz.trans (unit_eq (K := K) hK {y})
  exact ⟨z,hz,Spare.unit H hsp hm.1.1 hy hz,H.unit_even hK hz'⟩

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
