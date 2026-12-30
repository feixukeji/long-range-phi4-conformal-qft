import ConformalPhi4.WardMobileLaws
import ConformalPhi4.WardMobileForms

/-! Split the centered point at a layer with an arbitrary source
region. The second identity accounts for the point unit meeting the
source residual. -/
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
variable (ht : mass j ≤ T) (w : RealAt A y) (hw : AtMark A 0 X w.val.val)
  (h₈ : X.card ≤ 8) (α : ℝ)

include G hX hj hw in
lemma Context.mobile_collect (k l : ℕ) :
    mobilePair A g m k l j w.val.val (F.unitR k).val.val +
      finalValue A g m k l j (contact A g m k {Δ₀} w.val.val) =
      finalValue A g m k l j w.val.val := by
  have he : values (A.representative w.val) = w.val.val := rep_eq _
  have hi : Volume.Input A P.κ X (A.representative w.val) := by
    rw [Volume.Input,he]
    exact ⟨hX,hw,(Anchored.spec w.val).field,(Anchored.spec w.val).star⟩
  have h := G.links.early.collect k l X j hj _ hi Δ₀ rfl
  rw [he] at h
  rw [F.unit_data]
  exact h

include G hX hx hj ht hw in
lemma Context.mobile_pair_split (k l : ℕ) (v : A.RealV) :
    mobilePair A g m k l j w.val.val (v + α • F.unitR k).val.val +
      α * finalValue A g m k l j (contact A g m k {Δ₀} w.val.val) =
    mobilePair A g m k l j w.val.val v.val.val + α * finalValue A g m k l j w.val.val := by
  obtain ⟨_,N',_,hN⟩ := G.mobile_forms (hX.2 y hx) hj.1 ht k l
  have hh (v : A.RealV) : mobilePair A g m k l j w.val.val v.val.val = N' w v :=
    (hN w v).symm
  have hu := G.mobile_collect hX hj w hw k l
  rw [hh] at hu
  rw [hh,hh,map_add,map_smul,smul_eq_mul,← hu]
  ring

include G hX hx hj ht h₈ in
lemma Context.mobile_single_split (k l : ℕ) (v : A.RealV) (hv : Spare v.val a) :
    mobileSingle A g m k l j X (v + α • F.unitR k).val.val =
      mobileSingle A g m k l j X v.val.val + α * mobileZ A g m k l j X := by
  obtain ⟨z,hz,hz',_⟩ := F.mobile_unit hX G.spare h₈ hx k
  have h₁ := G.mobile_pair_split hX hx hj ht z hz' α k l v
  rw [hz,contact_comm] at h₁
  have hu := F.unit_spare G.spare k
  obtain ⟨v₁,hv₁,_⟩ := collect_spare F.critical rfl hX F.small F.units (Or.inl rfl)
    v hv hv.even (mem_union_right _ (mem_singleton_self Δ₀)) k
  obtain ⟨v₂,hv₂,_⟩ := collect_spare F.critical rfl hX F.small F.units (Or.inl rfl)
    (F.unitR k) hu hu.even (mem_union_right _ (mem_singleton_self Δ₀)) k
  rw [F.unit_data] at hv₂
  have he : (v₁+α • v₂).val.val = contact A g m k X (v+α • F.unitR k).val.val := by
    let L := collectMap A g m k X
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,hv₁,hv₂,F.unit_data]
    change L v.val.val + α • L (unitMark A g m k {Δ₀}) = L (v.val.val+α • unitMark A g m k {Δ₀})
    rw [map_add,map_smul]
  obtain ⟨R,_,hR,_⟩ := G.mobile_forms (y := Δ₀) rfl hj.1 ht k l
  have h₂ : R (v₁+α • v₂) = R v₁ + α * R v₂ := by rw [map_add,map_smul,smul_eq_mul]
  rw [hR,hR,hR,he,hv₁,hv₂] at h₂
  unfold mobileSingle mobileZ
  linarith only [h₁,h₂]

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
