import ConformalPhi4.WardMobileSplit
import ConformalPhi4.WardMobileSubtract

/-! Reading out the local charge in the original data model. Each
summand is represented at the point anchor, so the same remaining
linear functional applies to all of them. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk} (hy : y.lev = 0)
  (hX : IsPoly P.L 0 X) (hx : y ∈ X) (hj : Located X j) {a : ℝ}
variable (ht : mass j ≤ T) (hT : 0 ≤ T)
  (W : MobileStep A g m C B k y X j (sourceBound U.src T))
  (w : RealAt A y) (hw : AtMark A 0 X w.val.val)
  (v : A.RealV) (hv : Spare v.val a)

def CentralData (A : D.Dynamics P ε) (z : Data A) := ∃ u : A.RealV, u.val.val = z

include G hy ht in
lemma Context.center_merge (hj : Ward1.BC j) (k : ℕ) :
    CentralData A (toFineLayer P.L (merge A g m k j w.val.val v.val.val)) := by
  obtain ⟨M⟩ := G.ready.operator F.critical (y := Δ₀) hy rfl hj ht (Or.inl rfl) k
  obtain ⟨u,hu⟩ := second_anchor hy hj ht G.ready F.critical M w v
  exact ⟨u,hu.trans (M.formula _ _)⟩

include G ht in
lemma Context.center_shell (hj : Ward1.BC j) (k : ℕ) {z : Data A} (hz : CentralData A z) :
    CentralData A (shellImage A g m k j z) := by
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨Q⟩ := F.change G.ready.source G.small hj ht k
  exact ⟨_,Q.formula u⟩

include G hX hv in
lemma Context.center_contact_data (k : ℕ) :
    CentralData A (contact A g m k X v.val.val) := by
  obtain ⟨u,hu,_⟩ := collect_spare F.critical rfl hX F.small F.units (Or.inl rfl)
    v hv hv.even (mem_union_right _ (mem_singleton_self Δ₀)) k
  exact ⟨u,hu⟩

include G hy hv in
lemma Context.center_sum (k : ℕ) :
    CentralData A (collectedSum A g m k w.val v.val.val) := by
  have h (Y : Finset Blk) (hY : Y ∈ Flow.sm P.L y) :
      ∃ u : A.RealV, u.val.val = contact A g m (k+1) (nextRegion P.L Y) v.val.val :=
    G.center_contact_data (next_poly (small_legal (P := P) hy hY).1) v hv _
  choose! u hu using h
  refine ⟨∑ Y ∈ Flow.sm P.L y, A.movingCoeff g m k false w.val Y • u Y,?_⟩
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,collectedSum]
  exact sum_congr rfl fun Y hY => by rw [hu Y hY]

private lemma seven {V : Type} [AddCommGroup V] [Module ℝ V] (R : V →ₗ[ℝ] ℝ)
    (c α : ℝ) (x y z a b d e : V) :
    R (x + c • (y-z) + c • (a-b) + -d + -(α • e)) =
      R x + c * (R y - R z) + c * (R a - R b) + -R d + -(α * R e) := by
  simp only [map_add,map_neg,map_smul,map_sub,smul_eq_mul]

include G in
lemma Context.evaluate_seven {p : E3 → ℝ} (hp : Ward1.BC p) (ht : mass p ≤ T)
    (k l : ℕ) (c α : ℝ) {x y z a b d e : Data A}
    (hx : CentralData A x) (hy : CentralData A y) (hz : CentralData A z)
    (ha : CentralData A a) (hb : CentralData A b) (hd : CentralData A d)
    (he : CentralData A e) :
    let R := finalValue A g m k l p
    R (x + c • (y-z) + c • (a-b) + -d + -(α • e)) =
      R x + c * (R y - R z) + c * (R a - R b) + -R d + -(α * R e) := by
  intro r
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨e,rfl⟩ := he
  obtain ⟨R,_,hR,_⟩ := G.mobile_forms (y := Δ₀) rfl hp ht k l
  have H := seven (V := A.RealV) R c α x y z a b d e
  simp only [hR,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,Submodule.coe_neg] at H
  exact H

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
