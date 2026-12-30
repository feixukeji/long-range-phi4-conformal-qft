import ConformalPhi4.WardCenterRemainder

/-! Remainder columns after replacing all representatives. -/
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
variable (hp : coordSmall P)

def oddLoss (P : Plan N) (B ε : ℝ) :=
  2*oddRate P ε + (freePrice B + swapPrice P .linear)*ε^(1/4:ℝ)

def evenLoss (P : Plan N) (B ε : ℝ) :=
  2*evenRate P ε + (freePrice B + (unitSwap P + swapPrice P .square + swapPrice P .fourth))*ε^(1/4:ℝ)

lemma combined_pair (a b c d : A.V Δ₀) :
    A.combined ((a+b)-(c+d)) ≤ A.combined (a-c) + A.combined (b-d) := by
  rw [show a+b-(c+d) = (a-c)+(b-d) by abel]
  exact combined_add _ _

include H hr hm hL E hp in
theorem Critical.projected_one (hv : v ∈ A.physical Δ₀ (-1))
    (x : Vector A g m (k+1) .linear) :
    A.combined (E.central v - A.amplitude g m k .linear v • x.val) ≤
      oddLoss P B ε * A.combined v := by
  obtain ⟨r,hv',hb⟩ := H.replace_power hv hr hm hp x
  have he : (A.amplitude g m k .linear v • r).val =
      toFineLayer P.L (A.partOne g m k v) := by
    rw [amplitude_apply,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,hv',read_one hv]
    rfl
  exact chain_cost E hm (H.one_bound hm hL E hv he) hb

include H hr hm hL E hp in
theorem Critical.projected_two (hs : UnitsSmall P ε) (hv : v ∈ A.physical Δ₀ 1)
    {u : A.V Δ₀} (hu : A.IsUnit g m (k+1) u)
    (x : Vector A g m (k+1) .square) (y : Vector A g m (k+1) .fourth) :
    A.combined (E.central v -
      (A.realCoordinate g m k .scalar v • u + A.amplitude g m k .square v • x.val +
        A.amplitude g m k .fourth v • y.val)) ≤ evenLoss P B ε * A.combined v := by
  obtain ⟨r,h₀,b₀⟩ := H.replace_unit hv hr hm hp hs hu
  obtain ⟨s,h₂,b₂⟩ := H.replace_power hv hr hm hp x
  obtain ⟨t,h₄,b₄⟩ := H.replace_power hv hr hm hp y
  let c := A.realCoordinate g m k .scalar v
  let a := A.amplitude g m k .square v
  let b := A.amplitude g m k .fourth v
  have he : (c • r + a • s + b • t).val = toFineLayer P.L (A.partTwo g m k v) := by
    unfold c a b
    rw [amplitude_apply,amplitude_apply]
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,h₀,h₂,h₄,read_two hv]
    rfl
  refine chain_cost E hm (H.two_bound hm hL E hv he) ?_
  refine (combined_pair _ _ _ _).trans ((add_le_add ((combined_pair _ _ _ _).trans
    (add_le_add b₀ b₂)) b₄).trans_eq ?_)
  ring

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
