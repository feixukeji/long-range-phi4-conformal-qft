import ConformalPhi4.WardMobileShort
import ConformalPhi4.WardMobileEnds

/-! Tail pieces with the physical reach factor at the actual step. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4900000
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

include S hq in
theorem long (hi : mobileDepth r ≤ i) (hl : i < l) : V.cost q b l i := by
  obtain ⟨y,hy,W,w,hw,hu,hw',hd,hb,he⟩ := V.tail i hi
  let r' := 2*(blocks r).card
  let δ := clearance P.L r' x (i+1)
  have hX := (mobile_region P x r i).1
  have h₈ : (mobileRegion P.L x r i).card ≤ 8 :=
    eight_region (boxAt_poly P.odd.pos x r) (base_mem _ _) (boxAt_card _ _) ((Nat.le_succ _).trans hi)
  have hq' := S.located i
  have hh := MobileSetup.distance P x r i
  have hg : δ = 0 ∨ BlockGap (cover P.L {y}) (cover P.L {Δ₀}) δ :=
    hh.2.imp_right fun h z hz => h z ((image_mono (up (L := P.L))
      (singleton_subset_iff.mpr hy)) hz)
  have hstep : mobileRegion P.L x r (i+1) = nextRegion P.L (mobileRegion P.L x r i) :=
    regionAt_succ _ _ _
  have hmem : parentMark P.L y ∈ mobileRegion P.L x r (i+1) := by
    rw [hstep]; exact next_mem _ hy
  have hg' : δ = 0 ∨ BlockGap {parentMark P.L y} {Δ₀} δ :=
    (mobile_distance P x r (i+1)).imp_right fun h z hz => h z ((singleton_subset_iff.mpr hmem) hz)
  have hf : mobileFee U C T * (2:ℝ)^(-δ/2) ≤ K*Abstract.reach P.L ‖x‖ i := by
    have hp := mobileFee_pos U S.ctx.cp T
    have hn : 0 ≤ Abstract.reach P.L ‖x‖ i := by unfold Abstract.reach; positivity
    exact (mul_le_mul_of_nonneg_left (reach_bound P.odd.pos r' i x _ le_rfl) hp.le).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right S.late hn))
  have hc := W.pieces S.ctx (hX.2 _ hy) S.total (S.source_mass i) hX h₈ hh.1 hg'
    (q.parity i) (hq i).1 hq'.1 hg (hq i).2 (q.zero i) (V.c i) (V.c (i+1)-V.c i)
    w l x S.price hf
  have hi' := W.identity S.ctx hX hy hq' (S.bound i) S.total w hu (q.v i) (hq i).1 S.laws h₈
    (V.c i) (q.α i) (l-(i+1)) (hq (i+1)).1 (q.step i)
  dsimp only at hi' hc
  rw [← hd,add_sub_cancel] at hi'
  rw [← hi'] at hc
  simp only [cost,single,pair,Z,src,hw,hw',hb,he,next_at,hstep,show l-i=l-(i+1)+1 by omega,
    ← Nat.add_assoc n i 1]
  exact hc

include S hq in
theorem step (hi : i < l) : V.cost q b l i := by
  rcases lt_or_ge i (mobileDepth r) with h|h
  · exact V.short hq S h hi
  exact V.long hq S h hi

end MobileSource
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
