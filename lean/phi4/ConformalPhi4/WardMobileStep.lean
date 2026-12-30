import ConformalPhi4.WardMobileUnit

/-! The projected source step in a moving region. Different small
polymers may use different units even at the same anchor. -/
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
namespace Frame
open EndPoint
variable (F : Frame A g m C B) {n i : ℕ}

open Initial Volume BoxStep
open scoped SchwartzMap
variable {U : PairPlan P} {K T J R M : ℝ} {r l : ℕ} {f : Test} {x : R3}
  {odd : Bool} {b : ℕ → ℝ}
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
open BMS.Joint Source FluctuationLaw
variable {S : SourcePlan P} (hs : S.Ready D ε)
  {j : E3 → ℝ} {t : ℝ} (hj : Ward1.BC j) (ht : mass j ≤ t)
  (hy : y.lev = 0) {X : Finset Blk} (hX : IsPoly P.L 0 X)
  {v : A.V y} (hv : AtMark A 0 X v.val)
open Anchored

structure MobileStep (A : D.Dynamics P ε) (g m C B : ℝ) (k : ℕ)
    (y : Blk) (X : Finset Blk) (j : E3 → ℝ) (b : ℝ) where
  E : Operators A g m C B k y
  Q : MobileChange A g m k y j b
  Z : CoverUnits A g m k y
  u : RealAt A y
  exact_unit : u.val.val = unitMark A g m k X
  support : AtMark A 0 X u.val.val
  even_unit : Anchored.even u.val = u.val
  budget : Spare u.val (mobileCap P)

variable {F} (G : Context F U)

include G hj ht hX in
lemma Context.mobile (hx : y ∈ X) (h₈ : X.card ≤ 8) (k : ℕ) :
    Nonempty (MobileStep A g m C B k y X j (sourceBound U.src t)) := by
  have h₀ := hX.2 y hx
  obtain ⟨_,_,ops⟩ := G.ops
  obtain ⟨E,_⟩ := ops.maps k y
  obtain ⟨Q⟩ := F.mobile_change G.ready.source hj ht h₀ k
  obtain ⟨Z⟩ := F.critical.cover_units F.ready F.units h₀ k
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := F.mobile_unit hX G.spare h₈ hx k
  exact ⟨⟨E,Q,Z,u,h₁,h₂,h₃,h₄⟩⟩

namespace MobileStep
variable {a : ℝ} (W : MobileStep A g m C B k y X j a)

def coeff (_W : MobileStep A g m C B k y X j a) (w : A.V y) :=
  A.movingCoeff g m k false w

def scalar (w : A.V y) := ∑ Y ∈ Flow.sm P.L y, W.coeff w Y

def update (c : ℝ) (w : A.V y) :=
  W.Z.remainder W.E w + W.Q.map (c • W.u.val + w)

lemma accept (w : A.V y) (hw : AtMark A 0 X w.val) (c : ℝ) :
    AtMark A 0 X (c • W.u.val + w).val := by
  have h := Anchored.spec (c • W.u.val + w)
  refine ⟨h.support,fun Y hn φ => ?_,h.regular⟩
  rw [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply,W.support.2.1 Y hn φ,hw.2.1 Y hn φ,smul_zero,add_zero]

variable (F)
include F in
lemma real (c : ℝ) (w : RealAt A y) :
    RealData (W.update c w.val).val :=
  (A.realSpace _).add_mem (W.Z.real_rem F.critical W.E w.property)
    (W.Q.real _ ((A.realSpace y).add_mem ((A.realSpace y).smul_mem c W.u.property) w.property))

include F hs hj ht hX in
lemma supported (w : A.V y) (hw : AtMark A 0 X w.val) (c : ℝ) :
    AtMark A 0 (nextRegion P.L X) (W.update c w).val := by
  have h := Anchored.spec (W.update c w)
  have h₁ := W.Z.remainder_at F.critical W.E hw hX hs
  have h₂ := W.Q.supported F hs hj ht hX (W.accept w hw c)
  refine ⟨h.support,fun Y hn φ => ?_,h.regular⟩
  rw [update,Submodule.coe_add,Pi.add_apply,Pi.add_apply,h₁.2.1 Y hn φ,h₂.2.1 Y hn φ,add_zero]

include F hy in
lemma scalar_bound (w : A.V y) :
    |W.scalar w| ≤ movingPrice P * Anchored.size (Anchored.even w) :=
  (abs_sum_le_sum_abs _ _).trans (CoverUnits.total_scalar F.critical F.small hy w k)

include F hy in
theorem estimates (hR : RegionSmall P B ε) (ha : 0 ≤ a) (hT : 0 ≤ t)
    {s : ℝ} (h₀ : 0 ≤ s) (hc : mass j ≤ t*s) (hk : mobilePrice P a t ≤ K)
    (c : ℝ) (w : RealAt A y) :
    let b := Anchored.size w.val
    let e := Anchored.size (Anchored.even w.val)
    |W.scalar w.val| ≤ K*e ∧
    Anchored.size (W.update c w.val) ≤ ρ₀*b + K*s*(|c|+b) ∧
    Anchored.size (Anchored.even (W.update c w.val)) ≤ ρ₀*σ*e + K*(s*b+s^2*|c|) := by
  intro b e
  obtain ⟨_,h₁,_,h₂,_⟩ := W.Z.contraction F.critical F.small hy W.E F.large hR w
  obtain ⟨h₃,h₄⟩ := W.Q.inject ha hT h₀ hc hk W.even_unit W.budget.size_le c w.val
  refine ⟨(W.scalar_bound F hy w.val).trans
    (mul_le_mul_of_nonneg_right ((max_le_iff.mp hk).1) (apply_nonneg _ _)),?_,?_⟩
  · exact (map_add_le_add Anchored.size _ _).trans (add_le_add h₁ h₃.size_le)
  rw [update,map_add]
  exact (map_add_le_add Anchored.size _ _).trans (add_le_add h₂ h₄.size_le)

end MobileStep
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
