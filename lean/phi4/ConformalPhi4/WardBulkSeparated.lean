import ConformalPhi4.WardBulkDepth

/-! A separated pair with no spare weight on either initial input.
At each merge the spare exponent is taken at the output. -/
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

def fixedReach (P : Plan N) (r : ℕ) (x : R3) (l : ℕ) :=
  reachPrice (2*(blocks r).card) * Abstract.reach P.L ‖x‖ l

lemma fixedReach_pos (P : Plan N) (r : ℕ) (x : R3) (l : ℕ) :
    0 < fixedReach P r x l := by unfold fixedReach reachPrice Abstract.reach; positivity

lemma fixedReach_le (P : Plan N) (r : ℕ) (x : R3) (l k : ℕ) (hk : k ≤ l+1) :
    (2:ℝ)^(-clearance P.L (2*(blocks r).card) x k/2) ≤ fixedReach P r x l :=
  reach_bound P.odd.pos _ _ _ _ hk

lemma star_control (F : Frame A g m C B) {w : Data A} (κ : ℝ) :
    Volume.star A 0 0 w ≤ Volume.large A 0 0 κ w := by
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  exact star_le_large A (F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)) _ _

include G hj ht hw hr ha hb in
lemma Context.advance_again (n : ℕ) :
    ∃ z : Family A, values z = shellImage A g m n j (values w) ∧
      Volume.Input A (2*P.κ) (nextRegion P.L X) z ∧ RealData (values z) ∧
      Volume.large A 0 0 (2*P.κ) (values z) ≤ ENNReal.ofReal (stepPrice U T * a) := by
  have hε := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := F.small.2.trans (pow_le_one₀ A.S.small.range.1.le hε)
  obtain ⟨hs,hf⟩ := first_step F.critical G.ready hj ht n hw
  have h := hf.trans (mul_le_mul_of_nonneg_left hb zero_le)
  rw [← ENNReal.ofReal_mul (step_pos U T).le] at h
  obtain ⟨z,hz,hz'⟩ := realize h₀ (next_poly hw.1) hs (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨z,hz,hz'.double (.inl rfl),?_,?_⟩
  · rw [hz]; exact (oneMark_real F.critical hr n j).relabel
  rw [hz]; exact (large_double (.inl rfl)).trans h

lemma disconnect_sum (U : PairPlan P) (C T : ℝ) (l : ℕ) (b a t : ℝ) :
    disconnectPrice U C T l * b * (stepPrice U T * a) * (2*C*t) +
      fixedRate U C T ^ l * (U.rate T * b * a * t) =
    disconnectPrice U C T (l+1) * b * a * t := by
  rw [disconnectPrice]; ring

include G in
theorem Context.disconnected (n l i : ℕ)
    (hj : Located (mobileRegion P.L x r i) j) (ht : mass j ≤ T)
    (hw : Volume.Input A (2*P.κ) (mobileRegion P.L x r i) w) (hr : RealData (values w))
    (ha : 0 ≤ a) (hb : Volume.large A 0 0 (2*P.κ) (values w) ≤ ENNReal.ofReal a)
    (v : A.RealV) :
    |mobilePair A g m n l j (values w) v.val.val -
      finalValue A g m n l j (values w) * finalValue A g m n l 0 v.val.val| ≤
        disconnectPrice U C T l * fixedReach P r x (i+l) * a * Anchored.size v.val := by
  induction l generalizing n i j w a v with
  | zero =>
    obtain ⟨y,hy⟩ := hw.1.1.1
    have h := endpoint_prefix F.critical G.endSmall G.links.limits (hw.1.2 _ hy)
      (show Δ₀.lev = 0 from rfl) F.small n (mobile_distance P x r i) hw.2.1 hy hr ha
        ((star_control F _).trans hb) v
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (fixedReach_le P r x i i (by omega)) (by norm_num : (0:ℝ) ≤ 4))
      ha) (apply_nonneg _ _))
  | succ l ih =>
    have hs := step_pos U T
    have hc := G.cp
    have hu := U.rate_pos T
    have hq := fixedRate_pos U hc T
    have hd := disconnect_pos U hc T l
    have hf := fixedReach_pos P r x (i+(l+1))
    have hv := apply_nonneg Anchored.size v.val
    have he : mobileRegion P.L x r (i+1) = nextRegion P.L (mobileRegion P.L x r i) :=
      regionAt_succ _ _ _
    obtain ⟨z,hz,hz',hZ,hc'⟩ := G.advance_again hj ht hw hr ha hb n
    have hj' := located_next hj P.odd (scalingDimension ε)
    rw [← he] at hj' hz'
    have h := ih (n+1) (i+1) hj' (next_bound A ht) hz' hZ (mul_nonneg hs.le ha) hc' (F.freeR n v)
    have hV : (F.freeR n v).val.val = shellImage A g m n 0 v.val.val := F.free_formula n v
    rw [hz,hV,show i+1+l=i+(l+1) by omega] at h
    have h₁ := h.trans (mul_le_mul_of_nonneg_left (F.free_spare G.cp G.step n v).size_le
      (by positivity))
    have h₂ := G.hit_value hj ht hw hr ha hb (MobileSetup.distance P x r i).2 n l v
    have h₃ := fixedReach_le P r x (i+(l+1)) (i+1) (by omega)
    have h₄ := h₂.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        h₃ hu.le) ha) hv) (by positivity))
    rw [mobilePair_step,finalValue_step,finalValue_step,nextSource_zero,
      show ∀ a b c : ℝ, a+b-c = (a-c)+b by intros; ring]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₄).trans_eq
      (disconnect_sum U C T l (fixedReach P r x (i+(l+1))) a (Anchored.size v.val)))

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
