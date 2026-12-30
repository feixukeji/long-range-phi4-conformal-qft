import ConformalPhi4.WardFillRestore
import ConformalPhi4.WardPairSplit

/-! Collecting a hole commutes with the two field parities. -/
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
open Extraction Anchored

include H in
theorem contact_real (k : ℕ) {w : Data A} (hw : RealData w) :
    RealData (contact A g m k B₀ w) := by
  intro X φ
  have hr := input_real A g m k
  have hK : RealData (A.bulkInput g m k) := stepInput_real hr (H.adm k).support _
  have he {v : Data A} (h : RealData v) (Y) :
      conj (BMS.Unit.eval v φ Y) = BMS.Unit.eval v φ Y := by
    unfold BMS.Unit.eval; split_ifs; exact h _ _; exact map_zero _
  have hv : RealData (potentialAt A g m k) := fun _ _ => potential_real
    (Complex.conj_eq_iff_im.mpr hr.1) (Complex.conj_eq_iff_im.mpr hr.2.1) _ _ _
  simp only [contact,mergeAt,unitA,outside,map_sum,map_prod,map_mul,
    apply_ite (conj : ℂ → ℂ),map_zero,← Complex.exp_conj,map_neg,he hv,he hw,he hK]

def collectMap (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (B₀ : Finset Blk) :
    Module.End ℝ (Data A) where
  toFun := contact A g m k B₀
  map_add' u v := by
    funext X φ
    simp only [contact,mergeAt,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    unfold BMS.Unit.eval; split_ifs <;> simp [add_mul]
  map_smul' c u := by
    funext X φ
    simp only [contact,mergeAt,Pi.smul_apply,RingHom.id_apply,Complex.real_smul,mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    unfold BMS.Unit.eval; split_ifs <;> simp [Complex.real_smul,mul_assoc]

include H in
theorem contact_flip (k : ℕ) (w : Data A) :
    flipData (contact A g m k B₀ w) = contact A g m k B₀ (flipData w) := by
  funext X φ
  have hK (Y) (ψ) : A.bulkInput g m k Y (-ψ) = A.bulkInput g m k Y ψ :=
    stepInputK_neg (H.adm k).support (H.adm k).symmetry _ Y ψ
  have he (v : Data A) (Y) : BMS.Unit.eval v (-φ) Y = BMS.Unit.eval (flipData v) φ Y := by
    simp only [BMS.Unit.eval,map_neg,flipData]
  have hv : flipData (potentialAt A g m k) = potentialAt A g m k :=
    funext fun _ => funext fun _ => potential_neg MeasurableSet.univ _ _ _ _
  have hb : flipData (A.bulkInput g m k) = A.bulkInput g m k := funext fun Y => funext (hK Y)
  change contact A g m k B₀ w X (-φ) = _
  simp only [contact,he,hv,funext (he (A.bulkInput g m k)),hb]

include H in
theorem contact_parity (k : ℕ) {w : Data A} {s : ℂ} (hw : Parity A s w) :
    Parity A s (contact A g m k B₀ w) := by
  intro X φ
  change flipData (contact A g m k B₀ w) X φ = _
  rw [contact_flip H]
  unfold Parity at hw
  rw [contact,contact,mergeAt,mergeAt,mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  unfold BMS.Unit.eval; split_ifs <;> simp [flipData,hw,mul_assoc]

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
