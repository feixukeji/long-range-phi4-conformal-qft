import ConformalPhi4.WardInitialUnit
import ConformalPhi4.WardBulkSpare
import ConformalPhi4.WardFillRestore

/-! One spare power in the large-field norm, available on the
actual units and on the free output. -/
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
open Volume
variable {a b : ℝ} {v w : A.V y}

def Spare (v : A.V y) (a : ℝ) : Prop :=
  0 ≤ a ∧ Volume.large A 0 1 P.κ v.val ≤ ENNReal.ofReal a

namespace Spare

lemma mono (h : Spare v a) (ha : a ≤ b) : Spare v b :=
  ⟨h.1.trans ha,h.2.trans (ENNReal.ofReal_le_ofReal ha)⟩

lemma size_le (h : Spare v a) : Anchored.size v ≤ a := by
  apply (ENNReal.ofReal_le_ofReal_iff h.1).mp
  rw [Anchored.size_eq]
  exact (polymerNorm_weight_mono (by norm_num : (0:ℝ) ≤ 1) _).trans h.2

lemma smul (h : Spare v a) (c : ℝ) : Spare (c • v) (|c| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.1,?_⟩
  rw [ENNReal.ofReal_mul (abs_nonneg _),← Real.norm_eq_abs]
  exact (globalCost_smul (L := P.L) 1 A.S.rg.h (some P.κ) c (Anchored.spec v).regular).trans
    (mul_le_mul_of_nonneg_left h.2 zero_le)

lemma add (h₁ : Spare v a) (h₂ : Spare w b) : Spare (v+w) (a+b) := by
  refine ⟨add_nonneg h₁.1 h₂.1,?_⟩
  rw [ENNReal.ofReal_add h₁.1 h₂.1]
  refine le_trans ?_ (add_le_add h₁.2 h₂.2)
  unfold Volume.large globalFieldNorm
  refine (polymerNorm_mono_poly ?_).trans (polymerNorm_add_le _ _ _ _ _)
  intro X _
  obtain ⟨K,hK⟩ := (Anchored.spec v).regular X
  obtain ⟨J,hJ⟩ := (Anchored.spec w).regular X
  simp only [Submodule.coe_add,Pi.add_apply,← hK,← hJ]
  exact fieldNorm_add_le _ _ K J

lemma sub (h₁ : Spare v a) (h₂ : Spare w b) : Spare (v-w) (a+b) := by
  have h₃ : Spare (-w) b := by
    have h := h₂.smul (-1)
    rw [show (-1:ℝ) • w = -w from neg_one_smul ℝ w,abs_neg,abs_one,one_mul] at h
    exact h
  rw [sub_eq_add_neg]; exact h₁.add h₃

lemma move {x : Blk} (h : Spare v a) (he : y = x) : Spare (A.move he v) a := by
  subst x; exact h

open Anchored
lemma flip_bound (h : Spare v a) : Spare (A := A) (flip v) a := by
  refine ⟨h.1,le_trans ?_ h.2⟩
  unfold Volume.large globalFieldNorm
  refine polymerNorm_mono_poly fun X _ => iSup_le fun φ => ?_
  have h₁ := fieldJet_neg_le ((spec v).regular X) A.S.rg.h φ
  refine (ENNReal.div_le_div_right h₁ _).trans ?_
  exact le_iSup_of_le (-φ) (by rw [largeReg_neg])

lemma even (h : Spare v a) : Spare (A := A) (Anchored.even v) a := by
  rw [even_apply]
  exact ((h.add h.flip_bound).smul _).mono (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith)

lemma free (H : A.Critical g m) (hm : ModeReady P ε) (hC : 0 < C)
    (hstep : D.MarkedBound P 10 ε C) (E : Operators A g m C B k y) (v : A.V y) :
    Spare (E.free v) (2*C * Anchored.size v) := by
  refine ⟨mul_nonneg (by positivity) (apply_nonneg _ _),?_⟩
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C)]
  exact (EndPoint.free_spare H hm hC hstep E v).1

def unitPrice (P : Plan N) := Fill.unitPrice (Fill.base P.L 1) 1 1

lemma unit_pos (P : Plan N) : 0 < unitPrice P := by
  have h := zero_lt_one.trans P.L1
  unfold unitPrice Fill.unitPrice Fill.base; positivity

lemma unit (H : A.Critical g m) (hs : D.BulkSpare P 10 ε) (he : P.A*ε ≤ 1)
    (hy : y.lev = 0) (hv : v.val = EndPoint.unitMark A g m k {y}) :
    Spare v (unitPrice P) := by
  obtain ⟨K,hK⟩ := H.represents k
  have h₁ : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have h₂ : globalCost P.L 0 1 A.S.rg.h (some P.κ) (fun X => K X) ≤ ENNReal.ofReal 1 := by
    rw [hK]
    exact (polymerNorm_weight_mono (by norm_num : (1:ℝ) ≤ 10) _).trans (hs A g m H k)
  refine ⟨(unit_pos P).le,?_⟩
  rw [hv,EndPoint.unit_eq (K := K) hK]
  have hf := Fill.unit_global_weight (H.physical_good he k (Wick.single_poly P.L hy))
    P.odd h₁ (Wick.single_poly P.L hy) A.radius_pos.le (Or.inl rfl)
    (by simpa using P.κp.le : ∀ a, some P.κ = some a → 0 ≤ a) zero_le_one h₂
  rw [card_singleton] at hf
  exact hf

end Spare
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
