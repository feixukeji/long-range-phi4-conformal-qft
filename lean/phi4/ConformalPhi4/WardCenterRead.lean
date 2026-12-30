import ConformalPhi4.WardCenterRename

/-! Reading the two projected representatives back on layer zero. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
variable {v : A.V Δ₀} {δ : ℝ} (hv : v ∈ A.physical Δ₀ δ)
  (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε) (hL : (4096:ℝ)^9 ≤ P.L)
  (E : Operators A g m C B k Δ₀)

def imageMode (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : Mode) : Volume.Data A :=
  scaledMode P.L ε A.J.D.cov (A.input g m k).g (A.input g m k).m j

def partOne (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.V Δ₀) :=
  Volume.oddPart A g m k (A.representative v) Δ₀ 0 origin_cube true

def partTwo (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.V Δ₀) :=
  Volume.evenPart A g m k (A.representative v) Δ₀ 0 origin_cube

include hv in
theorem partsC (g m : ℝ) (k : ℕ) :
    let a (j : Mode) := A.coordinate g m k j v
    let w := A.imageMode g m k
    A.partOne g m k v = a .linear • w .linear ∧
    A.partTwo g m k v = a .scalar • w .scalar + a .square • w .square + a .fourth • w .fourth := by
  intro a w
  have hs (i) : Mirror.Symmetric i (fun X => A.representative v X) := by
    rw [rep_eq]; exact ((physical_iff v).mp hv).2.1 i
  exact center_formula (L := P.L) (e := ε) (σ := A.S.rg.σ) (hσ := A.S.rg.hσ)
    (M := A.J.M) (D := A.J.D) A.local_est P.κp.le A.alpha_nonneg A.radius_pos P.odd P.L180
    (A.input g m k).g (A.input g m k).m (A.representative v)
    ((rep_size v).symm.trans_ne ENNReal.ofReal_ne_top) hs

lemma coord_smul {σ : ℕ} {hσ : 2 ≤ σ} {a : ℝ} {b : ℂ} (h : (a:ℂ) = b)
    (w : RemainderData σ hσ) : b • w = a • w := by
  funext X φ
  simp only [Pi.smul_apply,smul_eq_mul,Complex.real_smul,h]

lemma swap_scalar {σ : ℕ} {hσ : 2 ≤ σ} {a : Mode → ℝ} {b : Mode → ℂ}
    {f g : RemainderData σ hσ} {w : Mode → RemainderData σ hσ}
    (h : ∀ j, (a j:ℂ) = b j)
    (hc : f = b .linear • w .linear ∧
      g = b .scalar • w .scalar + b .square • w .square + b .fourth • w .fourth) :
    f = a .linear • w .linear ∧
      g = a .scalar • w .scalar + a .square • w .square + a .fourth • w .fourth := by
  simp only [coord_smul (h _)] at hc
  exact hc

include hv in
theorem parts (g m : ℝ) (k : ℕ) :
    let a (j : Mode) := A.realCoordinate g m k j v
    let w := A.imageMode g m k
    A.partOne g m k v = a .linear • w .linear ∧
    A.partTwo g m k v = a .scalar • w .scalar + a .square • w .square + a .fourth • w .fourth :=
  swap_scalar (a := fun j => A.realCoordinate g m k j v)
    (b := fun j => A.coordinate g m k j v) (w := A.imageMode g m k)
    (fun j => coordinate_real g m k j v ((physical_iff v).mp hv).1) (partsC hv g m k)

lemma image_scalar (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) :
    toFineLayer P.L (A.imageMode g m k .scalar) = A.Pure Δ₀ (A.preWeight g m k) := by
  simp only [imageMode,scaledMode,Mode.degree,pow_zero,one_smul,liftMode]
  rw [rename_base P.odd,A.next]
  rfl

def powerMode : Wick.Power → Mode
  | .linear => .linear
  | .square => .square
  | .fourth => .fourth

lemma image_wick (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (j : Wick.Power) :
    toFineLayer P.L (A.imageMode g m k (powerMode j)) =
      Wick.rate P.L ε j • A.preData g m k Δ₀ 0 j := by
  cases j <;> simp only [imageMode,scaledMode,powerMode,liftMode,map_smul]
  all_goals rw [rename_atom P.odd,A.next]; rfl

include hv in
theorem read_one (g m : ℝ) (k : ℕ) :
    toFineLayer P.L (A.partOne g m k v) =
      A.realCoordinate g m k .linear v • (Wick.rate P.L ε .linear • A.preData g m k Δ₀ 0 .linear) := by
  rw [(parts hv g m k).1,map_smul]
  exact congrArg (A.realCoordinate g m k .linear v • ·) (image_wick A g m k .linear)

include hv in
theorem read_two (g m : ℝ) (k : ℕ) :
    let a (j : Mode) := A.realCoordinate g m k j v
    let w (j : Wick.Power) := Wick.rate P.L ε j • A.preData g m k Δ₀ 0 j
    toFineLayer P.L (A.partTwo g m k v) = a .scalar • A.Pure Δ₀ (A.preWeight g m k) +
      a .square • w .square + a .fourth • w .fourth := by
  intro a w
  rw [(parts hv g m k).2,map_add,map_add,map_smul,map_smul,map_smul,image_scalar]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (congrArg (a .square • ·) (image_wick A g m k .square)))
    (congrArg (a .fourth • ·) (image_wick A g m k .fourth))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
