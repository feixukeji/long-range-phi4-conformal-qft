import ConformalPhi4.WardFrame

/-! Redundant physical coordinates modulo the unit. Project only the
remainder column, leaving the errors of the Wick columns in that column. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp
namespace Frame
variable (F : Frame A g m C B)
local notation "OddZ" => A.Center (-1)
local notation "EvenZ" => A.Center 1
local notation "U" => A.V Δ₀

def oneCoeff (_F : Frame A g m C B) (k : ℕ) : ℝ × OddZ →ₗ[ℝ] ℝ :=
  Wick.rate P.L ε .linear • LinearMap.fst ℝ ℝ OddZ +
    (A.amplitude g m k .linear).comp ((A.physical Δ₀ (-1)).subtype.comp (LinearMap.snd ℝ ℝ OddZ))

def oneRest (k : ℕ) : ℝ × OddZ →ₗ[ℝ] U :=
  (F.step k).central.comp (F.readOdd k) - (F.oneCoeff k).smulRight (F.vectorAt (k+1) .linear)

lemma oneRest_apply (k : ℕ) (z : ℝ × OddZ) :
    F.oneRest k z = (F.step k).central (F.readOdd k z) - F.oneCoeff k z • F.vectorAt (k+1) .linear := by
  simp [oneRest]

lemma oneRest_mem (k : ℕ) (z : ℝ × OddZ) : F.oneRest k z ∈ A.physical Δ₀ (-1) := by
  rw [oneRest_apply]
  exact (A.physical Δ₀ (-1)).sub_mem
    ((F.step k).central_mem F.critical (F.readOdd_mem _ _))
    ((A.physical Δ₀ (-1)).smul_mem _ (F.vector_phys _ .linear))

def odd (k : ℕ) : Module.End ℝ (ℝ × OddZ) :=
  (F.oneCoeff k).prod ((F.oneRest k).codRestrict _ (F.oneRest_mem k))

theorem odd_apply (k : ℕ) (z : ℝ × OddZ) :
    (F.odd k z).1 = Wick.rate P.L ε .linear * z.1 + A.amplitude g m k .linear z.2.val ∧
    (F.odd k z).2.val = (F.step k).central (F.readOdd k z) -
        (F.odd k z).1 • F.vectorAt (k+1) .linear := by
  constructor
  · simp [odd,oneCoeff]
  · exact F.oneRest_apply k z

theorem odd_exact (k : ℕ) (z : ℝ × OddZ) :
    (F.step k).central (F.readOdd k z) = F.readOdd (k+1) (F.odd k z) := by
  rw [readOdd_apply _ (k+1),(F.odd_apply k z).2]
  abel

def project (_F : Frame A g m C B) : ℝ × ℝ × EvenZ →ₗ[ℝ] U :=
  (A.physical Δ₀ 1).subtype.comp ((LinearMap.snd ℝ ℝ EvenZ).comp (LinearMap.snd ℝ ℝ (ℝ × EvenZ)))

def unitCoeff (k : ℕ) : ℝ × ℝ × EvenZ →ₗ[ℝ] ℝ :=
  (A.realCoordinate g m k .scalar).comp F.project

def twoCoeff (k : ℕ) : ℝ × ℝ × EvenZ →ₗ[ℝ] ℝ :=
  Wick.rate P.L ε .square • LinearMap.fst ℝ ℝ (ℝ × EvenZ) +
    (A.amplitude g m k .square).comp F.project

def fourCoeff (k : ℕ) : ℝ × ℝ × EvenZ →ₗ[ℝ] ℝ :=
  Wick.rate P.L ε .fourth • ((LinearMap.fst ℝ ℝ EvenZ).comp (LinearMap.snd ℝ ℝ (ℝ × EvenZ))) +
    (A.amplitude g m k .fourth).comp F.project

def remove {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (T : Module.End ℝ X) (r : Y →ₗ[ℝ] X) (a b c : Y →ₗ[ℝ] ℝ) (x y z : X) : Y →ₗ[ℝ] X :=
  T.comp r - (a.smulRight x + b.smulRight y + c.smulRight z)

lemma remove_apply {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (T : Module.End ℝ X) (r : Y →ₗ[ℝ] X) (a b c : Y →ₗ[ℝ] ℝ) (x y z : X) (u : Y) :
    remove T r a b c x y z u = T (r u) - (a u • x + b u • y + c u • z) := by
  simp [remove]

lemma remove_mem {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (T : Module.End ℝ X) (r : Y →ₗ[ℝ] X) (a b c : Y →ₗ[ℝ] ℝ) (x y z : X) (u : Y)
    (V : Submodule ℝ X) (ht : T (r u) ∈ V) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    remove T r a b c x y z u ∈ V := by
  rw [remove_apply]
  exact V.sub_mem ht (V.add_mem (V.add_mem (V.smul_mem _ hx) (V.smul_mem _ hy)) (V.smul_mem _ hz))

def twoRest (k : ℕ) : ℝ × ℝ × EvenZ →ₗ[ℝ] U :=
  remove (X := U) (Y := ℝ × ℝ × EvenZ) (F.step k).central (F.readEven k) (F.unitCoeff k) (F.twoCoeff k) (F.fourCoeff k)
    (F.unit (k+1)) (F.vectorAt (k+1) .square) (F.vectorAt (k+1) .fourth)

lemma remove_physical (a b c : ℝ × ℝ × EvenZ →ₗ[ℝ] ℝ) (x y t : U)
    (T : Module.End ℝ U) (r : ℝ × ℝ × EvenZ →ₗ[ℝ] U) (z : ℝ × ℝ × EvenZ) :
    remove (X := U) (Y := ℝ × ℝ × EvenZ) T r a b c x y t z = T (r z) - (a z • x + b z • y + c z • t) := by
  exact remove_apply (X := U) (Y := ℝ × ℝ × EvenZ) T r a b c x y t z

lemma twoRest_apply (k : ℕ) (z : ℝ × ℝ × EvenZ) :
    F.twoRest k z = (F.step k).central (F.readEven k z) -
      (F.unitCoeff k z • F.unit (k+1) + F.twoCoeff k z • F.vectorAt (k+1) .square +
        F.fourCoeff k z • F.vectorAt (k+1) .fourth) := by
  unfold twoRest
  exact remove_physical (A := A) (F.unitCoeff k) (F.twoCoeff k) (F.fourCoeff k)
    (F.unit (k+1)) (F.vectorAt (k+1) .square) (F.vectorAt (k+1) .fourth) (F.step k).central (F.readEven k) z

lemma twoRest_mem (k : ℕ) (z : ℝ × ℝ × EvenZ) : F.twoRest k z ∈ A.physical Δ₀ 1 :=
  remove_mem (X := U) (Y := ℝ × ℝ × EvenZ) (F.step k).central (F.readEven k) (F.unitCoeff k) (F.twoCoeff k) (F.fourCoeff k)
    (F.unit (k+1)) (F.vectorAt (k+1) .square) (F.vectorAt (k+1) .fourth) z _
    ((F.step k).central_mem F.critical (F.readEven_mem k z)) (F.even_unit _)
    (F.vector_phys _ .square) (F.vector_phys _ .fourth)

def even (k : ℕ) : Module.End ℝ (ℝ × ℝ × EvenZ) :=
  (F.twoCoeff k).prod ((F.fourCoeff k).prod ((F.twoRest k).codRestrict _ (F.twoRest_mem k)))

theorem even_apply (k : ℕ) (z : ℝ × ℝ × EvenZ) :
    (F.even k z).1 = Wick.rate P.L ε .square * z.1 + A.amplitude g m k .square z.2.2.val ∧
    (F.even k z).2.1 = Wick.rate P.L ε .fourth * z.2.1 + A.amplitude g m k .fourth z.2.2.val ∧
    (F.even k z).2.2.val = (F.step k).central (F.readEven k z) -
      (F.unitCoeff k z • F.unit (k+1) + (F.even k z).1 • F.vectorAt (k+1) .square +
        (F.even k z).2.1 • F.vectorAt (k+1) .fourth) := by
  refine ⟨?_,?_,F.twoRest_apply k z⟩ <;> simp [even,twoCoeff,fourCoeff,project]

theorem even_exact (k : ℕ) (z : ℝ × ℝ × EvenZ) :
    (F.step k).central (F.readEven k z) =
      F.unitCoeff k z • F.unit (k+1) + F.readEven (k+1) (F.even k z) := by
  rw [readEven_apply _ (k+1),(F.even_apply k z).2.2]
  abel

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
