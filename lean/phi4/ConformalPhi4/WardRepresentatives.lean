import ConformalPhi4.WardParity
import ConformalPhi4.WardCollapseCost

/-! Even units and the relative two-norm cost of changing representatives
on the same critical trajectory. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open Ins Extraction
variable {R : Finset Blk} {b : Blk} {K : Family A}

theorem Critical.unit_even (H : A.Critical g m)
    (hK : (fun X => (K X).toFun) = A.bulkInput g m k) {u : A.V y}
    (hu : u.val = BMS.Unit.mark P.L (A.physicalWeight g m k) K R) :
    Anchored.even u = u := by
  apply (Anchored.even_iff _).mpr
  apply Subtype.ext
  funext X φ
  rw [Anchored.flip_val,hu]
  have hv (l) : BMS.Unit.cell (A.physicalWeight g m k) (-φ) l =
      BMS.Unit.cell (A.physicalWeight g m k) φ l := by
    simp only [BMS.Unit.cell,physicalWeight,map_neg,potential_neg MeasurableSet.univ]
  have h₁ (Y) (ψ) : K Y (-ψ) = K Y ψ :=
    (congrFun (congrFun hK Y) (-ψ)).trans ((stepInputK_neg (H.adm k).support
      (H.adm k).symmetry (A.J.D.C : E3 → ℝ) Y ψ).trans (congrFun (congrFun hK Y) ψ).symm)
  have h₂ (Y) : readSub K Y (-φ) = readSub K Y φ := by simp only [readSub,map_neg,h₁]
  simp only [BMS.Unit.mark,Pi.add_apply,BMS.Unit.pureWeight,BMS.Unit.correction,hv,h₂]

theorem Critical.collapse_estimate (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (hu : UnitsSmall P ε) (hR : IsPoly P.L 0 R) (h8 : R.card ≤ 8) (hb : b ∈ R)
    (hK : (fun X => (K X).toFun) = A.bulkInput g m k)
    (v : ∀ l : Blk, BMS.Field A.S.rg.σ A.S.rg.hσ {l} → ℂ)
    (hv : ∀ l, l ≠ b → v l = A.physicalWeight g m k l) (hw : Regular (v b)) :
    let r := BMS.Unit.correction P.L v (BMS.Unit.avoid P.L b K) R
    globalFieldNorm P.L 0 0 A.S.rg.h P.κ r ≤
        fieldNorm A.S.rg.h P.κ (v b) * unitCost P R (unitField P ε) ∧
    globalZeroNorm P.L 0 0 A.S.rg.t r ≤ zeroFieldNorm A.S.rg.t (v b) * unitCost P R (unitStar P ε) ∧
    ∀ Λ, R ⊆ Λ → ∀ φ : BMS.Field A.S.rg.σ A.S.rg.hσ Λ,
      let I := insertOne (Tch P.L) Λ (BMS.Unit.cell (A.physicalWeight g m k) φ) (fun Y => readSub K Y φ)
      I (BMS.Unit.eval (BMS.Unit.pureWeight v R) φ) =
        I (BMS.Unit.eval (BMS.Unit.pureWeight v {b}) φ) - I (BMS.Unit.eval r φ) := by
  intro r
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hg := H.physical_good he k hR
  obtain ⟨hf,hz⟩ := H.unit_rates he k
  rw [← hK] at hf hz
  have hp := P.Ap
  have hc := P.Cp
  have hε := A.S.small.range.1
  have ht : 0 ≤ A.S.rg.t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨hg.collapse_cost P.odd hb hR h8 hv hw hs A.radius_pos.le (.inl rfl) (q := some P.κ)
      (by simpa using P.κp.le) (by unfold unitField; positivity) hu.1 hf,
    hg.collapse_cost P.odd hb hR h8 hv hw hs ht (.inr rfl) (q := none)
      (by simp) (by unfold unitStar; positivity) hu.2 hz,
    fun _ h φ => BMS.Unit.collapse P.odd hb h hv K φ⟩

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
