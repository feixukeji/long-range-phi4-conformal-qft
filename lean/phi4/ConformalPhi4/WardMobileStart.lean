import ConformalPhi4.WardMobileOffset
import ConformalPhi4.WardMobileGap
import ConformalPhi4.WardHoleReal

/-! Prefix bounds with the location of the support chosen after
the depth and all norm constants. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Volume EndPoint Classical
set_option maxHeartbeats 1300000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m R M : ℝ} {A : D.Dynamics P ε} {B X : Finset Blk} {r n : ℕ} {f : Test}
  {j : E3 → ℝ} {L : ℕ} {k : Family A}

open ConformalPhi4.Lattice
variable {x : R3} {y : Blk} {i : ℕ}

open Dynamics
open FSp BMS.Reality

variable {U : PairPlan P} {T : ℝ} (hc : A.Critical g m)
  (hu : UnitsSmall P ε) (hU : U.Ready D ε)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)

def mobileDepth (r : ℕ) := 2*(blocks r).card + 1

def mobilePrefix (D : DCutoff) (U : PairPlan P) (M T : ℝ) (r : ℕ) :=
  max 1 (stepPrice U T) ^ mobileDepth r * startPrice D P M r

def mobileRun (A : D.Dynamics P ε) (g m : ℝ) (n r : ℕ) (x : R3) (f : Test) :=
  propagate A g m n (f ∘ euclid) (mobileSeed A g m n r x f)

def mobileRegion (L : ℕ) (x : R3) (r : ℕ) (i : ℕ) := regionAt L (boxAt x r) i
def mobileAnchor (L : ℕ) (x : R3) (i : ℕ) := anchorAt L (baseAt x) i

lemma mobile_region (P : Plan N) (x : R3) (r i : ℕ) :
    IsPoly P.L 0 (mobileRegion P.L x r i) ∧ mobileAnchor P.L x i ∈ mobileRegion P.L x r i ∧
      (mobileRegion P.L x r i).card ≤ (blocks r).card :=
  along_region (boxAt_poly P.odd.pos x r) (base_mem _ _) (boxAt_card _ _) i

lemma mobile_small (P : Plan N) (x : R3) (r : ℕ) :
    (mobileRegion P.L x r (mobileDepth r)).card ≤ 8 :=
  eight_region (boxAt_poly P.odd.pos x r) (base_mem _ _) (boxAt_card _ _) (Nat.le_succ _)

lemma mobile_distance (P : Plan N) (x : R3) (r i : ℕ) :
    clearance P.L (2*(blocks r).card) x i = 0 ∨
      BlockGap (mobileRegion P.L x r i) {Δ₀} (clearance P.L (2*(blocks r).card) x i) :=
  mobile_gap (boxAt_poly P.odd.pos x r) (base_mem _ _) (boxAt_card _ _) (base_cube x) i

include hc hu hU hf hr ht in
theorem mobile_early (n : ℕ) (hi : i ≤ mobileDepth r) :
    let w := mobileRun A g m n r x f i
    let a := if i = 0 then 2*P.κ else P.κ
    RealData w ∧ (∃ u : Family A, values u = w ∧ Volume.Input A a (mobileRegion P.L x r i) u) ∧
    large A 0 0 a w ≤ ENNReal.ofReal (mobilePrefix D U M T r) := by
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := hU.mode.2.trans (pow_le_one₀ A.S.small.range.1.le hε')
  obtain ⟨hv,hf',_,u,hk,hk'⟩ := mobile_seed hc hU.source.small hu h₀ hf hr n
  have hj := (hf.encloses hr).located hf.bounded.compact
  obtain ⟨ha,hb⟩ := finite_steps hc hU hj ht n hk' i
  rw [hk] at ha hb
  have hp := step_pos U T
  have hs := start_pos D P M r
  refine ⟨propagate_real hc hv n _ _,ha,(hb.trans (mul_le_mul_of_nonneg_left hf' zero_le)).trans ?_⟩
  rw [← ENNReal.ofReal_pow hp.le,← ENNReal.ofReal_mul (pow_nonneg hp.le _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hp.le (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hi)) hs.le)

include hc hu hU hf hr ht in
theorem mobile_start (n : ℕ) :
    let l := mobileDepth r
    ∃ w : RealAt A (mobileAnchor P.L x l),
      w.val.val = mobileRun A g m n r x f l ∧
      AtMark A 0 (mobileRegion P.L x r l) w.val.val ∧
      Anchored.size w.val ≤ mobilePrefix D U M T r := by
  intro l
  obtain ⟨hv,⟨u,he,ha⟩,hb⟩ := mobile_early hc hu hU hf hr ht n le_rfl
  have hl : mobileDepth r ≠ 0 := Nat.succ_ne_zero _
  rw [if_neg hl] at ha hb
  let w := ha.vector (mobile_region P x r l).2.1
  have hw : w.val = mobileRun A g m n r x f l := he
  have hp := step_pos U T
  have hs := start_pos D P M r
  refine ⟨⟨w,by change RealData w.val; rw [hw]; exact hv⟩,hw,ha.2.1,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ mobilePrefix D U M T r by
    unfold mobilePrefix; positivity)).mp
  change ENNReal.ofReal (Anchored.size w) ≤ _
  rw [Anchored.size_eq,hw]
  exact hb

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Initial
