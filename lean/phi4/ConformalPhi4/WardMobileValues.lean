import ConformalPhi4.WardMobileBudget

/-! The exact source and pair readings along the two trajectories. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 3900000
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
variable {F} {q : Track F n odd} (hq : q.Fits b)
  (V : MobileSource A g m C B U M T K n r x f)
variable (S : MobileSetup F U R M T K r x f)
namespace MobileSource

def den (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (x : R3) (f : Test) :=
  finalValue A g m n l (f ∘ euclid) (mobileSeed A g m n r x f)

def Z (i : ℕ) (A : D.Dynamics P ε) (g m : ℝ) (n l r : ℕ) (x : R3) (f : Test) :=
  mobileZ A g m (n+i) (l-i) (atSource A f i) (mobileRegion P.L x r i)

def src (l i : ℕ) := finalValue A g m (n+i) (l-i) (atSource A f i) (V.w i)
def total (l i : ℕ) := V.c i * Z i A g m n l r x f + V.src l i

lemma first (l : ℕ) : V.total l 0 = den A g m n l r x f := by
  obtain ⟨hc,_,_,_,hw,_⟩ := V.early 0 (Nat.succ_pos _)
  rw [total,src,hc,zero_mul,zero_add,hw]
  rfl

include S in
theorem invariant (l i : ℕ) (hi : i < l) : V.total l i = V.total l (i+1) := by
  have he : l-i = l-(i+1)+1 := by omega
  by_cases h : i < mobileDepth r
  · obtain ⟨hc,_,_,hc',_,hw'⟩ := V.early i h
    rw [total,total,hc,hc',zero_mul,zero_mul,zero_add,zero_add,src,src,hw',he,finalValue_step,
      next_at,← Nat.add_assoc n i 1]
  obtain ⟨y,hy,W,u,hw,hu,hw',hd,_,_⟩ := V.tail i (le_of_not_gt h)
  have H := W.denominator S.ctx (mobile_region P x r i).1 hy (S.located i) S.laws u hu
    (S.bound i) (V.c i) (l-(i+1))
  rw [← hd,add_sub_cancel] at H
  have hstep : mobileRegion P.L x r (i+1) = nextRegion P.L (mobileRegion P.L x r i) := regionAt_succ _ _ _
  rw [total,total,src,src,Z,Z,hw,hw',he,next_at,← Nat.add_assoc n i 1,hstep]
  exact H

include S in
theorem denominator (l i : ℕ) (hi : i ≤ l) :
    den A g m n l r x f = V.c i * Z i A g m n l r x f + V.src l i := by
  change _ = V.total l i
  induction i with
  | zero => exact (V.first _).symm
  | succ i ih => exact (ih (by omega)).trans (V.invariant S l i hi)

def sep (L r : ℕ) (x : R3) (i : ℕ) :=
  ¬ ∃ z ∈ mobileRegion L x r i, Tch L z Δ₀

lemma persists (P : Plan N) (r : ℕ) (x : R3) (i : ℕ) :
    ¬sep P.L r x i → ¬sep P.L r x (i+1) := by
  intro h
  obtain ⟨z,hz,he⟩ := not_not.mp h
  have hp := anchor_touch P.odd (show z.lev = Δ₀.lev from (mobile_region P x r i).1.2 _ hz) he
  rw [parent_origin] at hp
  apply not_not.mpr
  rw [mobileRegion,regionAt_succ]
  exact ⟨_,next_mem _ hz,hp⟩

def single (q : Track F n odd) (r : ℕ) (x : R3) (f : Test) (l i : ℕ) :=
  mobileSingle A g m (n+i) (l-i) (atSource A f i) (mobileRegion P.L x r i) (q.v i).val.val

def pair (q : Track F n odd) (l i : ℕ) :=
  mobilePair A g m (n+i) (l-i) (atSource A f i) (V.w i) (q.v i).val.val

def vacuum (q : Track F n odd) (l i : ℕ) :=
  finalValue A g m (n+i) (l-i) 0 (q.v i).val.val

variable (G : Context F U)
include G in
lemma no_source (q : Track F n odd) (l i : ℕ) (hi : i < l) :
    vacuum q l i = q.α i + vacuum q l (i+1) := by
  obtain ⟨R,_,hR,_⟩ := G.mobile_forms (y := Δ₀) rfl (located_zero {Δ₀}).1
    (le_rfl : mass 0 ≤ mass 0) (n+i+1) (l-(i+1))
  have he := congrArg R (q.step i)
  rw [map_add,map_smul,smul_eq_mul] at he
  simp only [hR,F.free_formula,F.unit_data] at he
  have hn : finalValue A g m (n+i+1) (l-(i+1)) 0 (unitMark A g m (n+i+1) {Δ₀}) = 1 :=
    G.links.normalized _ _
  rw [hn,mul_one] at he
  rw [vacuum,vacuum,show l-i=l-(i+1)+1 by omega,finalValue_step,nextSource_zero,← Nat.add_assoc n i 1]
  exact he.trans (add_comm _ _)

end MobileSource
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
