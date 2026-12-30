import ConformalPhi4.WardProbeTail

/-! Quantifier order for calibration. The auxiliary compact set and
all its prices are fixed before the small coupling. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X Y : Finset Blk}
  {w : Family A} {a d : ℝ}
  (hw : Volume.Input A (2*P.κ) X w) (hp : Located X j) (ht : mass j ≤ T)
  (hv : RealData (values w)) (ha : 0 ≤ a)
variable {u v z : Data A} (hX : IsPoly P.L 0 X)
  (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))
  (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
open Wick FluctuationLaw
variable (hx : Δ₀ ∈ X) (p : Option Power)
local notation "VX" => BMS.Field A.S.rg.σ A.S.rg.hσ X
variable {b₀ : ℕ} (hB : X.card ≤ b₀) (hj : Located X (f ∘ euclid))
  (hm : mass (f ∘ euclid) ≤ T)
open MobileSource
variable (hD : MobileFloor A g m) (h : BoundedTest R M f)
open Abstract (Column WickProbe Sample)
variable (law : ProbeLaw A g m) (hl : R + P.L ≤ (l:ℝ))
  (hlt : R+2 ≤ (l:ℝ)) (c : Column)
variable (H : Probe D P f R M a) {s Q : ℝ}

structure Allowance (D : DCutoff) (U : PairPlan P) (C R M T a : ℝ) (r l : ℕ) : Prop where
  support : R + P.L ≤ (l:ℝ)
  large : R+2 ≤ (l:ℝ)
  tail : (∫ x, onTail l (responseMajorant D U C R M T r) x) ≤ a/4

theorem allowance_exists (D : DCutoff) (U : PairPlan P) (C R M T : ℝ) (r : ℕ) (ha : 0 < a) :
    ∃ l, Allowance D U C R M T a r l := by
  have h₁ := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R+(P.L:ℝ)))
  have h₂ := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R+2))
  have h₃ := (integral_tail_zero (majorant_int D U C R M T r)).eventually_le_const
    (by positivity : (0:ℝ) < a/4)
  obtain ⟨l,hl,hl',ht⟩ := (h₁.and (h₂.and h₃)).exists
  exact ⟨l,hl,hl',ht⟩

variable (htail : Allowance D U C R M T a r l)

def sampleMargin (s a K ε : ℝ) := s*a/4 + K*ε^(1/3:ℝ)

def Context.calibrated (G : Context F U) (hD : MobileFloor A g m) (law : ProbeLaw A g m)
    (H : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
    (htail : Allowance D U C R M T a r l)
    (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
    (hs : 0 < s) (c : Column) (Z : ℕ → ℝ)
    (hi : ∀ n, |Z n - s * F.readProbe r f H.test.compact c n| ≤ Q * ε^(1/2:ℝ))
    (hp : ProbeRoom P D M (localScale D U R M T l) s a K Q ε) :
    Sample c ε Z (sampleMargin s a K ε) := by
  let W := F.window r l f H.test.compact
  let b := localScale D U R M T l
  have hb : 1 < b := localScale_big ..
  have hw := G.window_wick hr hS hm hD H.test law htail.support htail.large
  refine {
    C := b
    M := testWeight P D M
    δ := missing A
    scale := s
    extra := Q*ε^(1/2:ℝ) + s*a/4
    H := probeMean A f
    W := W
    cp := hb
    sp := hs
    wick := hw
    weight := probe_weight H.test c
    actual := fun n => H.response_integrable hb hw c n
      (onBall_meas (measurable_wick (F := F) hr H.test law n c.index) _).aestronglyMeasurable
    gaussian := fun n => gaussian_integrable A H.test.compact n c
    identify := ?_
    shell := ?_
  }
  · intro n
    refine (abs_sub_le _ (s * F.readProbe r f H.test.compact c n) _).trans
      (add_le_add (hi n) ?_)
    rw [← mul_sub,abs_mul,abs_of_pos hs,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((G.response_tail hr hm hD H.test law c l n).trans htail.tail) hs.le
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.lower A n c) hs.le)
  unfold ProbeRoom tailCharge at hp
  unfold sampleMargin b
  linarith only [hp]

def Context.actual_sample (G : Context F U) (hD : MobileFloor A g m) (law : ProbeLaw A g m)
    (H : Probe D P f R M a) (hr : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
    (htail : Allowance D U C R M T a r l)
    (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε)
    (c : Column) (hp : ProbeRoom P D M (localScale D U R M T l) 1 a K 0 ε) :
    Sample c ε (F.readProbe r f H.test.compact c) (a/4 + K*ε^(1/3:ℝ)) := by
  simpa only [sampleMargin,one_mul] using G.calibrated hD law H hr hm htail hS one_pos c
    (F.readProbe r f H.test.compact c) (fun _ => by simp) hp

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
