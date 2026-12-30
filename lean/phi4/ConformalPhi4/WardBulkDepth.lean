import ConformalPhi4.WardBulkMark
import ConformalPhi4.WardProbeLaw

/-! At fixed remaining depth the input at the origin needs only
weight zero. No projection is used after this starting time. -/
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
variable {F} (G : Context F U) {j : E3 → ℝ} {X : Finset Blk} (hx : y ∈ X)
  (hj : Located X j) (ht : mass j ≤ T)
  {w : Family A} {a t δ : ℝ} (hw : Volume.Input A (2*P.κ) X w)
  (hr : RealData (values w)) (ha : 0 ≤ a)
  (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
  (v : A.RealV) (hv : Anchored.size v.val ≤ t)
  (hd : δ = 0 ∨ BlockGap (cover P.L X) (cover P.L {Δ₀}) δ)

variable {q : ℝ} (hf : TestAt x R M f) (hr' : R+2 ≤ (r:ℝ)) (hm : mass (f ∘ euclid) ≤ T)
open MobileSource

def fixedRate (U : PairPlan P) (C T : ℝ) := 2*C + sourceBound U.src T * |T|

lemma fixedRate_pos (U : PairPlan P) (hC : 0 < C) (T : ℝ) : 0 < fixedRate U C T := by
  have := sourceBound_pos U.src T
  unfold fixedRate; positivity

include G ht in
theorem Context.value_bound (hj : Ward1.BC j) (n l : ℕ) (v : A.RealV) :
    |finalValue A g m n l j v.val.val| ≤ fixedRate U C T ^ l * Anchored.size v.val := by
  induction l generalizing j n v with
  | zero =>
    rw [pow_zero,one_mul]
    exact (Complex.abs_re_le_norm _).trans
      ((terminal_absolute (G.links.input.bound n) rfl v.val).2.trans (star_le F.small v.val))
  | succ l ih =>
    obtain ⟨Q⟩ := F.change G.ready.source G.small hj ht n
    rw [finalValue_step,show shellImage A g m n j v.val.val =
      (F.freeR n v + Q.map v).val.val from (Q.formula _).symm]
    have h₁ := (F.free_spare G.cp G.step n v).size_le
    have h₂ := Q.field v
    have hs := sourceBound_pos U.src T
    have h₃ : Anchored.size (F.freeR n v + Q.map v).val ≤ fixedRate U C T * Anchored.size v.val := by
      rw [fixedRate,add_mul]
      exact (map_add_le_add Anchored.size (F.freeR n v).val (Q.map v).val).trans
        (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ht.trans (le_abs_self T)) hs.le) (apply_nonneg _ _))))
    rw [pow_succ,mul_assoc]
    exact (ih (next_bound A ht) (nextSource_BC (zero_lt_one.trans P.L1) _ hj) _ _).trans
      (mul_le_mul_of_nonneg_left h₃ (pow_nonneg (fixedRate_pos U G.cp T).le _))

def disconnectPrice (U : PairPlan P) (C T : ℝ) : ℕ → ℝ
  | 0 => 4
  | l+1 => disconnectPrice U C T l * stepPrice U T * (2*C) + fixedRate U C T ^ l * U.rate T

lemma disconnect_pos (U : PairPlan P) (hC : 0 < C) (T : ℝ) (l : ℕ) :
    0 < disconnectPrice U C T l := by
  have := fixedRate_pos U hC T
  have := step_pos U T
  have := U.rate_pos T
  induction l with
  | zero => norm_num [disconnectPrice]
  | succ l ih => rw [disconnectPrice]; positivity

include G hj ht hw hr ha hb hd in
lemma Context.hit_value (n l : ℕ) (v : A.RealV) :
    let z := toFineLayer P.L (merge A g m n j (values w) v.val.val)
    |finalValue A g m (n+1) l (nextSource P.L (scalingDimension ε) j) z| ≤
      fixedRate U C T ^ l * (U.rate T * (2:ℝ)^(-δ/2) * a * Anchored.size v.val) := by
  obtain ⟨z,he,hb'⟩ := G.hit_at hj ht hw hr ha hb v le_rfl hd n
  dsimp only
  rw [← he]
  exact (G.value_bound (next_bound A ht) (nextSource_BC (zero_lt_one.trans P.L1) _ hj.1) _ l z).trans
    (mul_le_mul_of_nonneg_left hb' (pow_nonneg (fixedRate_pos U G.cp T).le _))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
