import ConformalPhi4.WardEarlyJoined

/-! A collision during the initial segment. Both inputs may
still be measured with the enlarged regulator. -/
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
variable (I : EndPoint.Input A g m) (cuts : Cuts A g m) (h : Normalized A g m)
  (room : Room P B ε)
open Initial Volume 
open scoped SchwartzMap
variable {j : E3 → ℝ} {U : PairPlan P} (hu : U.Ready D ε) (hs : U.src.Small ε)
  {T K : ℝ} (hT : 0 ≤ T)
  (hK : runPrice P (sourceBound U.src T) T ≤ K)
variable {r l : ℕ} {w : Family A} {a : ℝ}
    (hj : Located (blocks r) j) (ht : mass j ≤ T)
    (hw : Volume.Input A (2*P.κ) (regionAt P.L (blocks r) i) w)
    (hr : RealData (values w)) (ha : 0 ≤ a)
    (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
local notation "σ" => Abstract.shell P.L (scalingDimension ε)
local notation "ρ₀" => Abstract.rate P.L (scalingDimension ε)
variable {z : Family A} {B₁ : Finset Blk} {p : E3 → ℝ} {d b : ℝ}
  (hz : Volume.Input A (2*P.κ) B₁ z) (hz' : RealData (values z))
  (hp : Ward1.BC p) (hp' : mass p ≤ T)
  (hd : d = 0 ∨ BlockGap (cover P.L (regionAt P.L (blocks r) i)) (cover P.L B₁) d)
  (hb' : 0 ≤ b) (hz₁ : Volume.large A 0 0 (2*P.κ) (values z) ≤ ENNReal.ofReal b)

def merged (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (p : E3 → ℝ) (u v : Data A) :=
  relabelRemainder P.L 0 1 (merge A g m n p u v)

include F hu hw hr ha hb hz hz' hp hp' hd hb' hz₁ in
theorem early_merge (n : ℕ) :
    let q := merged A g m n p (values w) (values z)
    let W := U.rate T * (2:ℝ)^(-d/2) * a * b
    RealData q ∧
      (∃ u : Family A, values u = q ∧
        Volume.Input A (2*P.κ) (regionAt P.L (blocks r) (i+1)) u) ∧
      Volume.large A 0 0 (2*P.κ) q ≤ ENNReal.ofReal W ∧ Volume.large A 0 0 P.κ q ≤ ENNReal.ofReal W := by
  intro q W
  let S := regionAt P.L (blocks r) i
  let V := merge A g m n p (values w) (values z)
  obtain ⟨hm,hf,_⟩ := hu.pinned_any F.critical (Or.inr rfl) hw hz hp hp' n
  have ho : AtMark A 1 (cover P.L S) V :=
    ⟨hm.1,fun X hx => hm.2.1 X (fun h => hx (subset_union_left.trans h)),hm.2.2⟩
  have ho' : AtMark A 0 (regionAt P.L (blocks r) (i+1)) q := by
    rw [regionAt_succ]
    exact relabel_support ho
  have hg : Volume.large A 1 0 P.κ V ≤
      ENNReal.ofReal ((2:ℝ)^(-d/2)) * Volume.large A 1 11 P.κ V :=
    PairPlan.distance (hw.1.1.1.image _) (hz.1.1.1.image _) hm hd (by norm_num : (0:ℝ) ≤ 10)
      (fun X => fieldNorm A.S.rg.h P.κ (V X))
      (fun X hx => by change V X = _ at hx; simp [hx,fieldNorm])
  have hl : Volume.large A 0 0 P.κ q ≤ ENNReal.ofReal W := by
    change Volume.large A 0 0 P.κ (relabelRemainder P.L 0 1 V) ≤ _
    unfold Volume.large
    rw [relabelRemainder_globalFieldNorm P.odd.pos _ _ _ (fun X _ => (ho.2.2 X).fixed.smooth 0)]
    have hu' := U.rate_pos T
    have hf' := hf.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le) hz₁ zero_le zero_le)
    refine hg.trans ((mul_le_mul_of_nonneg_left hf' zero_le).trans_eq ?_)
    unfold W
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hu'.le]
    ac_rfl
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := hu.mode.2.trans (pow_le_one₀ A.S.small.range.1.le hε')
  have hbox : IsPoly P.L 0 (regionAt P.L (blocks r) (i+1)) := by
    rw [regionAt_succ]; exact isPoly_blockAtLayer P.odd.pos (cover_poly P.odd hw.1)
  have hh := (large_double (A := A) (v := q) (Or.inl rfl)).trans hl
  exact ⟨(merge_real F.critical hr hz' n p).relabel,realize h₀ hbox ho'
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh),hh,hl⟩

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
