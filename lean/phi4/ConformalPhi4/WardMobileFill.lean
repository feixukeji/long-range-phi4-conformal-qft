import ConformalPhi4.WardMobileSequence

/-! Filling at any of the small covers costs at most eight extra
binary powers in the distance gain. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hy : y.lev = 0)
    (W : MobileStep A g m C B k y X j (sourceBound U.src T))
    (hT : 0 ≤ T) {s δ : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (ht : mass j ≤ T*s)
open Anchored
open PairPlan (component)

def fillCap (P : Plan N) := Fill.unitPrice ((P.L:ℝ)^5) 1 8

lemma fillCap_pos (P : Plan N) : 0 < fillCap P := by
  have := zero_lt_one.trans P.L1
  unfold fillCap Fill.unitPrice; positivity

lemma fill_le (P : Plan N) (h : X.card ≤ 8) : fillPrice P X ≤ fillCap P :=
  Fill.price_mono (one_le_pow₀ P.L1.le) zero_le_one h

lemma widen {z : Blk} (hX : IsPoly P.L 0 X) (h₈ : X.card ≤ 8) (hx : y ∈ X)
    (h : δ = 0 ∨ BlockGap {y} {z} δ) :
    ∃ d : ℝ, (d = 0 ∨ BlockGap X {z} d) ∧
      (2:ℝ)^(-d/2) ≤ 2^8*(2:ℝ)^(-δ/2) := by
  refine ⟨δ-16,?_,?_⟩
  · right
    intro u hu v hv
    rcases h with h|h
    · exact ⟨0,by linarith [abs_nonneg ((u.pos 0:ℝ)-v.pos 0)]⟩
    obtain ⟨a,ha⟩ := h y (mem_singleton_self _) v hv
    refine ⟨a,?_⟩
    have hb : (X.card:ℝ) ≤ 8 := by exact_mod_cast h₈
    linarith [polymer_diameter P.odd.pos hX hx hu a,
      abs_sub_le (y.pos a:ℝ) (u.pos a) (v.pos a)]
  rw [show -(δ-16)/2 = (8:ℕ) + -δ/2 by norm_num; ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast]

def coverRate (P : Plan N) (C : ℝ) := fillCap P * (2*C) * 2^8

lemma coverRate_pos (P : Plan N) (hC : 0 < C) : 0 < coverRate P C := by
  have := fillCap_pos P
  unfold coverRate; positivity

variable (E : Operators A g m C B k Δ₀)
  (hg : δ = 0 ∨ BlockGap {parentMark P.L y} {Δ₀} δ)
  {v : A.RealV} (hv : Parity A (PairPlan.sign odd) v.val.val)

include G hy hg hv in
theorem cover_fill {Y : Finset Blk} (hY : Y ∈ Flow.sm P.L y) :
    let Z := nextRegion P.L Y
    ∃ z : A.RealV, z.val.val = contact A g m (k+1) Z (E.free v.val).val ∧
      Parity A (PairPlan.sign odd) z.val.val ∧
      Anchored.size z.val ≤ coverRate P C * (2:ℝ)^(-δ/2) * Anchored.size v.val := by
  intro Z
  have h := small_legal (P := P) hy hY
  have hZ := next_poly h.1
  have h₈ : Z.card ≤ 8 := (next_card P.L Y).trans h.2.1
  obtain ⟨d,hd,hb⟩ := widen hZ h₈ (next_mem P.L h.2.2) hg
  have hf : Δ₀ ∈ Z ∪ {parentMark P.L Δ₀} := mem_union_right _ (mem_singleton.mpr (parent_origin P).symm)
  rw [← parent_origin P] at hd
  obtain ⟨z,hz,hp,hw,_⟩ := restored_vector F.critical F.small G.cp G.step F.units E v hv hZ hf hd
  refine ⟨z,hz,hp,hw.trans ?_⟩
  have hC := G.cp
  have hc := fillCap_pos P
  have hl := fill_le P h₈
  have hv' := apply_nonneg Anchored.size v.val
  unfold coverRate
  rw [mul_assoc (fillCap P * (2*C)) _ _]
  gcongr

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
