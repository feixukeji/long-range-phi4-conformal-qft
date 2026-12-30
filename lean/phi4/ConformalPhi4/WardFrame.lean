import ConformalPhi4.WardCenterProjected
import ConformalPhi4.Abstract.Columns

/-! A single frame of centered representatives for every scale. -/
open MeasureTheory Finset Filter
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 1100000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp
variable {δ : ℝ}

structure Frame (A : D.Dynamics P ε) (g m C B : ℝ) where
  critical : A.Critical g m
  ready : A.WickReady
  small : ModeReady P ε
  units : UnitsSmall P ε
  large : (4096:ℝ)^9 ≤ P.L
  coeff : coordSmall P
  step : ∀ i, Operators A g m C B i Δ₀
  vector : ∀ i j, Vector A g m i j
  unit : ℕ → A.V Δ₀
  exact_unit : ∀ i, A.IsUnit g m i (unit i)
  even_unit : ∀ i, unit i ∈ A.physical Δ₀ 1

theorem Critical.frame (H : A.Critical g m) (hr : A.WickReady) (hm : ModeReady P ε)
    (hu : UnitsSmall P ε) (hl : (4096:ℝ)^9 ≤ P.L) (hp : coordSmall P)
    {K K₂ : ℝ} (h : LinearSteps A g m K K₂ C B) : Nonempty (Frame A g m C B) := by
  choose u he hu' using H.center_unit hr hu
  exact ⟨⟨H,hr,hm,hu,hl,hp,fun i => (h.maps i Δ₀).choose,
    fun i j => Classical.choice (H.vector hr i j),u,he,hu'⟩⟩

namespace Frame
variable (F : Frame A g m C B)
local notation "OddZ" => A.Center (-1)
local notation "EvenZ" => A.Center 1
local notation "U" => A.V Δ₀

def vectorAt (k : ℕ) (j : Wick.Power) : U := (F.vector k j).val

lemma vector_phys (k : ℕ) (j : Wick.Power) : F.vectorAt k j ∈ A.physical Δ₀ j.sign :=
  (F.vector k j).mem

def readOdd (k : ℕ) : ℝ × OddZ →ₗ[ℝ] U :=
  (LinearMap.fst ℝ ℝ OddZ).smulRight (F.vectorAt k .linear) +
    (A.physical Δ₀ (-1)).subtype.comp (LinearMap.snd ℝ ℝ OddZ)

lemma readOdd_apply (k : ℕ) (z : ℝ × OddZ) :
    F.readOdd k z = z.1 • F.vectorAt k .linear + z.2.val := by
  simp [readOdd]

lemma readOdd_mem (k : ℕ) (z : ℝ × OddZ) : F.readOdd k z ∈ A.physical Δ₀ (-1) := by
  rw [readOdd_apply]
  exact (A.physical Δ₀ (-1)).add_mem
    ((A.physical Δ₀ (-1)).smul_mem _ (F.vector_phys _ .linear)) z.2.property

def readEven (k : ℕ) : ℝ × ℝ × EvenZ →ₗ[ℝ] U :=
  (LinearMap.fst ℝ ℝ (ℝ × EvenZ)).smulRight (F.vectorAt k .square) +
    ((LinearMap.fst ℝ ℝ EvenZ).comp (LinearMap.snd ℝ ℝ (ℝ × EvenZ))).smulRight (F.vectorAt k .fourth) +
    (A.physical Δ₀ 1).subtype.comp ((LinearMap.snd ℝ ℝ EvenZ).comp
      (LinearMap.snd ℝ ℝ (ℝ × EvenZ)))

lemma readEven_apply (k : ℕ) (z : ℝ × ℝ × EvenZ) :
    F.readEven k z = z.1 • F.vectorAt k .square + z.2.1 • F.vectorAt k .fourth + z.2.2.val := by
  simp [readEven]

lemma readEven_mem (k : ℕ) (z : ℝ × ℝ × EvenZ) : F.readEven k z ∈ A.physical Δ₀ 1 := by
  rw [readEven_apply]
  let Y := A.physical Δ₀ 1
  exact Y.add_mem (Y.add_mem (Y.smul_mem _ (F.vector_phys _ .square))
    (Y.smul_mem _ (F.vector_phys _ .fourth))) z.2.2.property

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
