import ConformalPhi4.WardRealMode
import ConformalPhi4.WardRealStep
import ConformalPhi4.WardModeCost

/-! Real structure along the critical orbit. -/
open MeasureTheory Finset Filter
open scoped ComplexConjugate ENNReal Pointwise
namespace ConformalPhi4.BMS.Reality
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 900000
variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {g m : ℂ} {u : StepInput σ hσ}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}

lemma unit (L : ℕ) (B : Finset Blk) {K : ∀ X, Activity σ hσ X}
    {v : ∀ l : Blk, Field σ hσ {l} → ℂ}
    (hK : RealData (fun X => K X)) (hv : ∀ l φ, conj (v l φ) = v l φ) :
    RealData (BMS.Unit.mark L v K B) := by
  intro X φ
  have he (l) : conj (BMS.Unit.cell v φ l) = BMS.Unit.cell v φ l := by
    unfold BMS.Unit.cell; split_ifs; exact hv _ _; exact map_one _
  have hm (Y) : conj (readSub K Y φ) = readSub K Y φ := by
    unfold readSub; split_ifs; exact hK _ _; exact map_zero _
  simp only [BMS.Unit.mark,BMS.Unit.pureWeight,BMS.Unit.correction,Pi.add_apply,
    map_add,apply_ite (conj : ℂ → ℂ),map_sum,map_prod,map_mul,he,hm,map_zero]

lemma atom (hg : conj g = g) (hm : conj m = m) (y : Blk) (z : E3)
    (j : Wick.Power) (v : ℝ) : RealData (Wick.atom (hσ := hσ) y z j g m v) := by
  intro X φ
  unfold Wick.atom
  split_ifs <;> simp only [Wick.mark,Wick.poly,map_mul,Complex.conj_ofReal,
    ← Complex.exp_conj,map_neg,potential_real hg hm,map_zero]

end
end ConformalPhi4.BMS.Reality

open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open BMS.Reality FSp
open scoped ComplexConjugate

lemma input_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) : RealInput P.L 0 (A.input g m k) :=
  A.S.rg.real_input _

theorem Operators.real (H : A.Critical g m) (T : Operators A g m C B k y)
    (v : A.V y) (hv : RealData v.val) : RealData (T.free v).val := by
  obtain ⟨o,hf,_⟩ := T.realize v
  rw [hf,o.free_eq]
  have hw : RealData (fun X => A.representative v X) := by rw [rep_eq]; exact hv
  exact (Reality.marked (A.input_real g m k) (H.adm k).support o.line o.bulk (rep_support v) hw).relabel

theorem Critical.unit_real (H : A.Critical g m) {R : Finset Blk} {K : Family A}
    (hK : (fun X => (K X).toFun) = A.bulkInput g m k) :
    RealData (BMS.Unit.mark P.L (A.physicalWeight g m k) K R) := by
  have hr := A.input_real g m k
  have hB : RealData (fun X => K X) := by
    rw [hK]; exact stepInput_real hr (H.adm k).support _
  refine Reality.unit _ _ hB fun l φ => ?_
  rw [physicalWeight,← Complex.exp_conj,map_neg,potential_real
    (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1)]

theorem wick_real (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (y : Blk) (z : E3) (j : Wick.Power) :
    RealData (A.wickData g m k y z j) := by
  have hr := A.input_real g m k
  exact Reality.atom (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1) _ _ _ _

theorem coordinate_real (g m : ℝ) (k : ℕ) (j : Projection.Mode)
    (v : A.V Δ₀) (hv : RealData v.val) :
    (A.realCoordinate g m k j v : ℂ) = A.coordinate g m k j v := by
  have hr := A.input_real g m k
  have hw : RealData (fun X => A.representative v X) := by rw [rep_eq]; exact hv
  have ht : RealData (A.fineV g m k) := fun _ _ => potential_real
    (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1) _ _ _
  have hf : RealData (A.averageData v) := Reality.average hw A.J.M.P
  have hh : conj (A.coordinate g m k j v) = A.coordinate g m k j v :=
    total_real hf ht P.L j (ctAt P.L ε A.J.D.cov)
  rw [realCoordinate,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Complex.reCLM_apply]
  have hc : A.coordinateMap g m k j v = A.coordinate g m k j v := by
    simp only [coordinateMap,LinearMap.coe_mk,AddHom.coe_mk]
  rw [hc]
  exact Complex.conj_eq_iff_re.mp hh

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
