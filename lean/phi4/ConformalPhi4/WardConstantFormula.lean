import ConformalPhi4.WardFrameFamily

/-! The constant row at the origin. Only the coefficient of the
identity in the ordinary monomial basis is removed. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open FSp
variable (ho : Odd L) (hl : 180 ≤ L)
  (e : ℝ) (D : Cov) (μ : Measure Sm) (g m : ℂ) (w : ∀ X, Activity σ hσ X)

def rawConstant (L : ℕ) (e : ℝ) (D : Cov) (μ : Measure Sm)
    (g m : ℂ) (w : ∀ X, Activity σ hσ X) :=
  ∑ X ∈ sm L Δ₀, coefficient L e D μ g m (w X)

theorem raw_eq (v : ℝ) (f V : RemainderData σ hσ) :
    coeff₀ L f V = Mode.scalar.total L v f V - v * Mode.square.total L v f V +
      3*(v:ℂ)^2 * Mode.fourth.total L v f V := by
  obtain ⟨a,_,b,c⟩ := Mode.totals L v f V
  rw [a,b,c,constantW,squareW]
  ring

include ho hl in
theorem scalar_piece (Z : Finset Blk) (φ : Field σ hσ Z) :
    (rawConstant L e D μ g m w • liftMode L e D g m .scalar : RemainderData σ hσ) Z φ =
      ∑ X ∈ legalFibre L Δ₀ Z, if X.card ≤ 8 then
        coefficient L e D μ g m (w X) * Complex.exp (-coarse L e D g m φ) else 0 := by
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,← sum_filter]
  by_cases he : Z = {up (L := L) Δ₀}
  · subst Z
    rw [center_fibre ho hl,← sum_mul]
    simp [liftMode,base,rawConstant,coarse]
  have hh : (legalFibre L Δ₀ Z).filter (fun X => X.card ≤ 8) = ∅ := by
    refine eq_empty_of_forall_notMem fun X hx => ?_
    obtain ⟨h,h8⟩ := mem_filter.mp hx
    obtain ⟨hs,hX⟩ := mem_filter.mp h
    obtain ⟨_,hy,hZ⟩ := mem_filter.mp hs
    exact he (hZ.symm.trans (center_cover ho hl
      ((mem_sm_iff (l := Δ₀) ho.pos).mpr ⟨hX,h8,hy⟩)))
  rw [hh,sum_empty]
  simp [liftMode,base,he]

end
end ConformalPhi4.BMS.Projection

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

def raw (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) (v : A.V Δ₀) :=
  rawConstant P.L ε A.J.D.cov A.J.M.P (A.input g m k).g (A.input g m k).m (A.representative v)

def scalarMap (A : D.Dynamics P ε) (g m : ℝ) (k : ℕ) : A.V Δ₀ →ₗ[ℝ] ℝ :=
  let a := ctAt P.L ε A.J.D.cov
  A.realCoordinate g m k .scalar - a • A.realCoordinate g m k .square +
    (3*a^2) • A.realCoordinate g m k .fourth

theorem scalar_real (g m : ℝ) (k : ℕ) (hv : RealData v.val) :
    (A.scalarMap g m k v : ℂ) = A.raw g m k v := by
  have he : A.raw g m k v = coeff₀ P.L (A.averageData v) (A.fineV g m k) := rfl
  rw [he,raw_eq (ctAt P.L ε A.J.D.cov)]
  simp only [scalarMap,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,coordinate_real g m k _ v hv]
  rfl

lemma raw_flip (g m : ℝ) (k : ℕ) (v : A.V Δ₀) :
    A.raw g m k (Anchored.flip v) = A.raw g m k v := by
  unfold raw rawConstant
  refine sum_congr rfl fun X _ => ?_
  unfold Projection.coefficient matchZero meanMark
  rw [A.J.M.integral_flip]
  simp only [add_zero,map_neg,congrFun (rep_eq (Anchored.flip v)) X,congrFun (rep_eq v) X,
    Anchored.flip_val,neg_neg]

theorem scalar_flip (g m : ℝ) (k : ℕ) (hv : RealData v.val) :
    A.scalarMap g m k (Anchored.flip v) = A.scalarMap g m k v := by
  have hh : RealData (Anchored.flip v).val := fun X φ => hv X (-φ)
  exact Complex.ofReal_injective ((scalar_real g m k hh).trans
    ((raw_flip g m k v).trans (scalar_real g m k hv).symm))

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
