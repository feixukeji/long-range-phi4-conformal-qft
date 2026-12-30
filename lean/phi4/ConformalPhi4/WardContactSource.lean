import ConformalPhi4.WardContactData
import ConformalPhi4.WardRunEndpoint

/-! Stitch the initial and canonical source paths and identify the
denominator by induction through the changes of representative. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {F} (S : ContactSetup F U T J K R M r f)
  (W : SourcePath F U T K M r n f) (V : PointPath A g m C B n y odd J b)

include S in
theorem ContactSetup.path (n : ℕ) : Nonempty (SourcePath F U T K M r n f) := by
  obtain ⟨c,b,e,w,hb,h₀,h₁,h₂,h₃,h₄⟩ := F.canonical_sequence S.input S.cuts S.normalized
    S.room S.ready S.small S.total S.scalar S.test S.radius S.mass_le S.initial n
  let q := residualData A g m n r f w
  have hq (i : ℕ) : q (r+1+i) = (w i).val.val := by
    unfold q residualData
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  refine ⟨⟨c,b,e,q,hb,h₀,?_,?_⟩⟩
  · intro i hi
    obtain ⟨h₅,h₆,h₇⟩ := h₁ i hi
    have he (i) (h : i < r+1) : q i = Initial.run A g m n r f i := if_pos h
    refine ⟨h₅,h₆,h₇,?_,he i hi,?_⟩
    · rcases lt_or_eq_of_le (show i+1 ≤ r+1 by omega) with h|h
      · exact (h₁ _ h).1
      rw [h]; exact h₂
    · rcases lt_or_eq_of_le (show i+1 ≤ r+1 by omega) with h|h
      · exact he _ h
      rw [h]; exact (hq 0).trans h₃
  · intro i hi
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi
    have he := h₄ a
    rw [Nat.add_assoc n (r+1) a] at he
    obtain ⟨hb',he',hd,Q,hQ⟩ := he
    rw [Nat.add_assoc (r+1) a 1]
    exact ⟨w a,w (a+1),Q,hq a,hq (a+1),hb',he',hd,hQ⟩

namespace SourcePath

def den (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (f : Test) :=
  (terminal A g m (n+l) (Initial.run A g m n r f l)).re

def Z (F : Frame A g m C B) (n l : ℕ) (f : Test) (i : ℕ) :=
  result A g m (n+i) (l-i) (atSource A f i) (F.unitR (n+i))

def src (l i : ℕ) :=
  finalValue A g m (n+i) (l-i) (atSource A f i) (W.w i)

def total (l i : ℕ) := W.c i * Z F n l f i + W.src l i

lemma initial (l : ℕ) : W.total l 0 = den A g m n l r f := by
  have h₁ := W.early 0 (Nat.succ_pos _)
  rw [total,h₁.1,zero_mul,zero_add,src,h₁.2.2.2.2.1]
  rfl

include S in
theorem invariant (l i : ℕ) (hi : i < l) : W.total l i = W.total l (i+1) := by
  have he : l-i = l-(i+1)+1 := by omega
  by_cases ha : i < r+1
  · obtain ⟨hc,_,_,hd,hv,hw⟩ := W.early i ha
    rw [total,total,hc,hd,zero_mul,zero_add,zero_mul,zero_add,src,src,hv,hw,finalValue,finalValue,
      he,propagate_first,atSource,atSource,sourceAt_succ,Initial.run]
    rw [propagate,show n+i+(l-(i+1)+1) = n+(i+1)+(l-(i+1)) by omega,← Nat.add_assoc n i 1]
    rfl
  obtain ⟨u,u',Q,hw,hw',_,_,_,hu⟩ := W.tail i (le_of_not_gt ha)
  have hm := (S.source_mass i).trans (mul_le_of_le_one_right S.total
    (pow_le_one₀ (shell_bounds A).1.le (shell_bounds A).2.le))
  have hq := UnitLaws.den F S.input S.ready S.small S.total Q S.units
    (S.center (le_of_not_gt ha)) hm (l-(i+1)) hu
  rw [add_sub_cancel] at hq
  rw [total,total,Z,Z,src,src,hw,hw',he,atSource,atSource,sourceAt_succ,← Nat.add_assoc n i 1]
  exact hq

include S in
theorem denominator (l i : ℕ) (hi : i ≤ l) :
    den A g m n l r f = W.c i * Z F n l f i + W.src l i := by
  change _ = W.total l i
  induction i with
  | zero => exact (W.initial _).symm
  | succ i ih => exact (ih (by omega)).trans (invariant S W l i hi)

end SourcePath
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
