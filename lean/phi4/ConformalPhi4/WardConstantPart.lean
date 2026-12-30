import ConformalPhi4.WardConstantReal
import ConformalPhi4.WardConstantRates

/-! The actual constant projection on the real anchored space, for
any transport with the prescribed free step. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp
namespace Frame
variable (F : Frame A g m C B)
local notation "OddZ" => A.Center (-1)
local notation "EvenZ" => A.Center 1
local notation "U" => A.V Δ₀
open Abstract

def unitR (k : ℕ) : A.RealV :=
  ⟨F.unit k,((physical_iff _).mp (F.even_unit k)).1⟩

def freeR (k : ℕ) : A.RealV →ₗ[ℝ] A.RealV :=
  ((F.step k).central.comp (A.realSpace Δ₀).subtype).codRestrict _ (central_real F.critical (F.step k))

def scalarR (_F : Frame A g m C B) (k : ℕ) : A.RealV →ₗ[ℝ] ℝ :=
  (A.scalarMap g m k).comp (A.realSpace Δ₀).subtype

def subtract {X : Type} [AddCommGroup X] [Module ℝ X]
    (S : X →ₗ[ℝ] X) (a : X →ₗ[ℝ] ℝ) (u : X) := S - a.smulRight u

lemma subtract_apply {X : Type} [AddCommGroup X] [Module ℝ X]
    (S : X →ₗ[ℝ] X) (a : X →ₗ[ℝ] ℝ) (u v : X) :
    subtract S a u v = S v - a v • u := by simp [subtract]

def restR (k : ℕ) : A.RealV →ₗ[ℝ] A.RealV :=
  subtract (X := A.RealV) (F.freeR k) (F.scalarR k) (F.unitR (k+1))

lemma rest_formula (k : ℕ) (v : A.RealV) :
    F.restR k v = F.freeR k v - F.scalarR k v • F.unitR (k+1) :=
  by rfl

theorem identityR (k : ℕ) (v : A.RealV) :
    F.freeR k v = F.scalarR k v • F.unitR (k+1) + F.restR k v := by
  rw [rest_formula]
  abel

lemma scalarR_apply (k : ℕ) (v : A.RealV) :
    F.scalarR k v = A.scalarMap g m k v.val := by
  rw [scalarR,LinearMap.comp_apply]; rfl

lemma freeR_apply (k : ℕ) (v : A.RealV) :
    (F.freeR k v).val = (F.step k).central v.val := by
  rfl

lemma restR_apply (k : ℕ) (v : A.RealV) :
    (F.restR k v).val = constantRest (F.step k) (F.unit (k+1)) v.val := by
  rw [rest_formula,Submodule.coe_sub,
    Submodule.coe_smul_of_tower,freeR_apply,scalarR_apply,rest_apply]
  rfl

lemma scalarR_even (k : ℕ) (v : A.RealV) : F.scalarR k (A.realEven v) = F.scalarR k v := by
  rw [scalarR_apply,scalarR_apply,scalar_even]

lemma parity_adjust (v u : A.RealV) (a : ℝ) (hu : A.realEven u = u) :
    A.realEven (v - a • u) = A.realEven v - a • u := by
  apply Subtype.ext
  have h : Anchored.even u.val = u.val := congrArg Subtype.val hu
  rw [realEven_apply,Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,h,
    Submodule.coe_sub,Submodule.coe_smul_of_tower,realEven_apply]

lemma restR_even (k : ℕ) (v : A.RealV) : F.restR k (A.realEven v) = A.realEven (F.restR k v) := by
  have h₁ : F.freeR k (A.realEven v) = A.realEven (F.freeR k v) := by
    apply Subtype.ext
    rw [freeR_apply,realEven_apply,realEven_apply,freeR_apply,central_even F.critical]
  have h₂ : A.realEven (F.unitR (k+1)) = F.unitR (k+1) :=
    Subtype.ext (unit_fixed (F.even_unit _))
  rw [rest_formula,scalarR_even,h₁,
    rest_formula]
  exact (parity_adjust _ _ _ h₂).symm

variable (hc : SmallScalar P B ε)

include hc in
theorem scalar_bounds (k : ℕ) (v : A.RealV) :
    let r := Abstract.rate P.L (scalingDimension ε)
    |F.scalarR k v| ≤ scalarPrice P * A.combined v.val ∧
    |F.scalarR k v| ≤ scalarPrice P * Anchored.size v.val ∧
    Anchored.size (F.restR k v).val ≤ r * Anchored.size v.val ∧
    A.combined (F.restR k v).val ≤ r * A.combined v.val := by
  intro r
  rw [scalarR_apply,restR_apply]
  obtain ⟨h₁,h₂⟩ := F.critical.scalar_cost F.small k v.val
  obtain ⟨h₃,h₄⟩ := F.critical.constant_rest (v := v.val) v.property F.ready F.small F.large
    (F.step k) F.units (F.exact_unit _) (Or.inl rfl)
  exact ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right hc.1 (apply_nonneg _ _)),
    h₄.trans (mul_le_mul_of_nonneg_right hc.1 (combined_nn _))⟩

include hc in
theorem even_gain (k : ℕ) (v : A.RealV) (he : A.realEven v = v) :
    Anchored.size (F.restR k v).val ≤
      Abstract.rate P.L (scalingDimension ε) * Abstract.shell P.L (scalingDimension ε) * Anchored.size v.val := by
  have hv : Anchored.even v.val = v.val := congrArg Subtype.val he
  rw [restR_apply]
  have h := F.critical.constant_rest (v := v.val) v.property F.ready F.small F.large
    (F.step k) F.units (F.exact_unit _) (Or.inr ⟨hv,rfl⟩)
  exact h.1.trans (mul_le_mul_of_nonneg_right hc.2 (apply_nonneg _ _))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
