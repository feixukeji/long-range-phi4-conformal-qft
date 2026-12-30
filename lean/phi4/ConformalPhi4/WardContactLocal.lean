import ConformalPhi4.WardPointValues

/-! The projected recurrence, on either side of the first contact.
Only the source support determines which estimate is used. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 4500000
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
open SourcePath

lemma run_next (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (f : Test) (i : ℕ) :
    Initial.run A g m n r f (i+1) =
      advance A g m (n+i) (atSource A f i) (Initial.run A g m n r f i) := by
  rw [Initial.run,propagate]; rfl

lemma next_at (A : D.Dynamics P ε) (f : Test) (i : ℕ) :
    atSource A f (i+1) = nextSource P.L (scalingDimension ε) (atSource A f i) :=
  sourceAt_succ _ _ _ _

namespace PointPath

def stepCharge (x : R3) (l i : ℕ) :=
  Abstract.Pieces K σ ρ₀ i l odd (K*b i*Abstract.reach P.L ‖x‖ i)
    (W.c (i+1)-W.c i) (W.c i) (W.b i) (W.e i)
    (W.c i * V.single F f l i + V.pair W l i -
      (W.c (i+1)*V.single F f l (i+1) + V.pair W l (i+1) +
        V.α i*(W.c (i+1)*Z F n l f (i+1) + W.src l (i+1))))

variable (hx : x.ofLp ∈ cube y.pos)

include S hx in
theorem short_step (hi : i < r+1) (hl : i < l) : V.stepCharge W x l i := by
  obtain ⟨_,_,ops⟩ := S.ops
  have hq := F.prefix_pieces S.input S.cuts S.normalized S.room S.ready S.small S.total S.cost
    ops S.endSmall S.limits V.level S.test S.radius S.mass_le S.early S.spare hx hi n l odd
    (V.E i) (V.v i) (V.v (i+1)) (V.image i) (V.bounded i) (V.scalar i) S.price S.extra S.first
  obtain ⟨hc,hb,he,hd,hw,hw'⟩ := W.early i hi
  simp only [stepCharge,pair,src,hc,hb,he,hd,hw,hw',sub_zero,zero_mul,zero_add,
    run_next A g m n r f i,next_at A f i,show l-i=l-(i+1)+1 by omega,← Nat.add_assoc n i 1]
  exact hq

include S hx in
theorem long_step (hi : r+1 ≤ i) (hl : i < l) : V.stepCharge W x l i := by
  obtain ⟨_,_,ops⟩ := S.ops
  obtain ⟨u,u',Q,hw,hw',hb,he,hd,hq⟩ := W.tail i hi
  have hh := centered_gap (P := P) hx (show r ≤ i by omega)
  have hfee : contactPrice U C J (Spare.unitPrice P) T * (2:ℝ)^(-clearance P.L r x (i+1)/2)
      ≤ K*Abstract.reach P.L ‖x‖ i := by
    have hp := contactPrice_pos U T S.cp S.price (Spare.unit_pos P).le
    have hn : 0 ≤ Abstract.reach P.L ‖x‖ i := by unfold Abstract.reach; positivity
    exact (mul_le_mul_of_nonneg_left (reach_bound P.odd.pos r i x _ le_rfl) hp.le).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right S.late hn))
  have hq' := F.law_change S.input S.cuts S.normalized S.room S.ready S.small S.total S.cost
    S.cp S.step (S.center hi) Q (anchor_level P.L V.level i) hh.1 hh.2
    (V.E i) (V.parity i) (V.bounded i) (V.spare i) (V.scalar i) (V.odd_zero i) S.price
    u (S.source_mass i) ops S.endSmall S.limits S.scalar S.spare S.units (W.c i) l x hfee
    (V.v (i+1)) u' hd hq (V.spare _) (V.image i)
  simp only [changeValue,add_sub_cancel] at hq'
  simp only [stepCharge,pair,single,src,Z,hw,hw',hb,he,next_at A f i,
    show l-i=l-(i+1)+1 by omega,← Nat.add_assoc n i 1]
  exact hq'

include S hx in
theorem step (i : ℕ) (hi : i < l) : V.stepCharge W x l i := by
  rcases lt_or_ge i (r+1) with h|h
  · exact short_step S W V hx h hi
  · exact long_step S W V hx h hi

end PointPath
end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
