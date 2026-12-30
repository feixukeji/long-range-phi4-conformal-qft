import ConformalPhi4.WardConstantFormula

/-! The real-valued anchored space for transport of source marks.
No parity or reflection constraint is imposed. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} (hv : RealData v.val)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)
open scoped ComplexConjugate

def realSpace (A : D.Dynamics P ε) (y : Blk) : Submodule ℝ (A.V y) where
  carrier := {w | RealData w.val}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro u w hu hw X φ
    change conj (u.val X φ + w.val X φ) = _
    rw [map_add,show conj (u.val X φ) = _ from hu X φ,show conj (w.val X φ) = _ from hw X φ]
    rfl
  smul_mem' := by
    intro a u hu X φ
    change conj (a • u.val X φ) = a • u.val X φ
    rw [Complex.real_smul,map_mul,Complex.conj_ofReal,show conj (u.val X φ) = _ from hu X φ]

abbrev RealV (A : D.Dynamics P ε) := ↥(A.realSpace Δ₀)

lemma even_real (v : A.RealV) : Anchored.even v.val ∈ A.realSpace Δ₀ := by
  rw [Anchored.even_apply]
  have hv : Anchored.flip v.val ∈ A.realSpace Δ₀ := fun X φ => v.property X (-φ)
  exact (A.realSpace Δ₀).smul_mem _ ((A.realSpace Δ₀).add_mem v.property hv)

def realEven (A : D.Dynamics P ε) : Module.End ℝ A.RealV :=
  (Anchored.even.comp (A.realSpace Δ₀).subtype).codRestrict _ even_real

lemma realEven_apply (v : A.RealV) : (A.realEven v).val = Anchored.even v.val := rfl

lemma realEven_proj (v : A.RealV) : A.realEven (A.realEven v) = A.realEven v := by
  apply Subtype.ext
  rw [realEven_apply,realEven_apply,Anchored.even_even]

lemma scalar_even (g m : ℝ) (k : ℕ) (v : A.RealV) :
    A.scalarMap g m k (A.realEven v).val = A.scalarMap g m k v.val := by
  have h := scalar_flip g m k (v := v.val) v.property
  rw [realEven_apply,Anchored.even_apply,map_smul,map_add,h,smul_eq_mul]
  ring

include H in
lemma central_real (v : A.RealV) : E.central v.val ∈ A.realSpace Δ₀ := by
  change RealData (E.central v.val).val
  rw [Operators.central,LinearMap.comp_apply,move_val]
  exact E.real H _ v.property

include H in
theorem central_even (v : A.V Δ₀) :
    E.central (Anchored.even v) = Anchored.even (E.central v) := by
  have ht {x y : Blk} (he : x = y) (u : A.V x) :
      A.move he (Anchored.even u) = Anchored.even (A.move he u) := by
    subst y; rfl
  rw [Operators.central,LinearMap.comp_apply,LinearMap.comp_apply,(E.parity H v).1,ht]

lemma unit_fixed {u : A.V Δ₀} (hu : u ∈ A.physical Δ₀ 1) :
    Anchored.even u = u := by
  rw [Anchored.even_iff]
  exact ((physical_iff u).mp hu).2.2.trans (one_smul _ _)

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
