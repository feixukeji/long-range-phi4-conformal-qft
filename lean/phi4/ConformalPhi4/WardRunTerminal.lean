import ConformalPhi4.WardPointTerminal
import ConformalPhi4.WardSourceSequence

/-! Uniform endpoint bounds on each segment of the actual source run. -/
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
variable {R M : ℝ} {r : ℕ} {f : Test}
    (hf : BoundedTest R M f) (hr : R+2 ≤ (r:ℝ)) (ht : mass (f ∘ euclid) ≤ T)
    (hc : initialBudget D U M T r ≤ K)
    (hε : EndPoint.Small P ε) (hl : Limits A g m)

lemma central_block (P : Plan N) (r i : ℕ) : Δ₀ ∈ regionAt P.L (blocks r) i := by
  induction i with
  | zero => exact mem_blocks.mpr fun a => by simp
  | succ i ih =>
    rw [regionAt_succ]
    have h : parentMark P.L Δ₀ ∈ nextRegion P.L (regionAt P.L (blocks r) i) :=
      mem_image_of_mem _ (mem_image_of_mem _ ih)
    rwa [parent_origin] at h

include F hu hf hr ht in
theorem prefix_bounds (n i : ℕ) (hi : i < r+1) :
    let q := Initial.run A g m n r f i
    let t := prefixPrice D U M T r
    let a := if i = 0 then 2*P.κ else P.κ
    RealData q ∧ (∃ u : Family A, values u = q ∧ Volume.Input A a (regionAt P.L (blocks r) i) u) ∧
    Volume.large A 0 0 a q ≤ ENNReal.ofReal t ∧ Volume.star A 0 0 q ≤ ENNReal.ofReal t := by
  intro q t a
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have h₀ := hu.mode.2.trans (pow_le_one₀ A.S.small.range.1.le hε')
  obtain ⟨hR,hs',_,k,hk,hk'⟩ := shifted_unit F.critical hu.source.small F.units h₀ hf hr n
  have hj := (encloses_blocks hr hf.1).located hf.compact
  obtain ⟨hw,hb⟩ := finite_steps F.critical hu hj ht n hk' i
  rw [hk] at hw hb
  have hf' : Volume.large A 0 0 a q ≤ ENNReal.ofReal t := by
    have hp := step_pos U T
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (step_price_le D U M T hi.le))
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hp.le]
    exact hb.trans (mul_le_mul_of_nonneg_left hs' zero_le)
  exact ⟨propagate_real F.critical hR n _ _,hw,hf',(star_le_large A h₀ _ _).trans hf'⟩

def AtZero (A : D.Dynamics P ε) (w : Data A) (e : ℝ) : Prop :=
  ∃ z : A.RealV, (∀ X, z.val.val X 0 = w X 0) ∧ Anchored.size z.val ≤ e

include F hu hf hr ht in
theorem early_zero (n i : ℕ) (hi : i < r+1) :
    AtZero A (Initial.run A g m n r f i) (prefixPrice D U M T r) := by
  obtain ⟨hw,⟨v,hv,hv'⟩,_,hb⟩ := F.prefix_bounds hu hf hr ht n i hi
  have ha := hv'.2.1
  rw [hv] at ha
  have hp : 0 ≤ prefixPrice D U M T r := by have := start_pos D P M r; unfold prefixPrice; positivity
  exact terminal_lift ha (central_block P r i) hw hp hb

lemma late_zero (w : A.RealV) :
    AtZero A w.val.val (Anchored.size (A.realEven w).val) := by
  refine ⟨A.realEven w,fun X => ?_,le_rfl⟩
  rw [realEven_apply,NoiseMap.even_value,neg_zero]; ring

lemma anchor_level (L : ℕ) (hy : y.lev = 0) (i : ℕ) : (anchorAt L y i).lev = 0 := by
  cases i with
  | zero => exact hy
  | succ i => rw [anchor_step]; rfl

include F hε hl in
theorem connected_zero {x : R3} (hy : y.lev = 0) (hx : x.ofLp ∈ cube y.pos)
    {e : ℝ} {w : Data A} (hw : AtZero A w e) (hk : 4 * reachPrice r ≤ K)
    (n i : ℕ) (v : RealAt A (anchorAt P.L y i)) {a : ℝ} (ha : Anchored.size v.val ≤ a) :
    |(endpointPair A g m (n+i) w v.val.val).re -
      (terminal A g m (n+i) w).re * readReal g m (n+i) v| ≤
      K * a * Abstract.reach P.L ‖x‖ i * e := by
  have hg := region_gap P.odd (by have := P.L180; omega) hx r i
  have hg' : clearance P.L r x i = 0 ∨ BlockGap {Δ₀} {anchorAt P.L y i} (clearance P.L r x i) :=
    hg.imp_right fun h z hz => h z ((singleton_subset_iff.mpr (central_block P r i)) hz)
  obtain ⟨z,hz,hb⟩ := hw
  have h := endpoint_cost F.critical hε hl rfl (anchor_level P.L hy i) F.small (n+i) hg' z v
  simp only [readReal,terminal,terminalSum,endpointPair,hz] at h
  have hv := apply_nonneg Anchored.size v.val
  have hu' := apply_nonneg Anchored.size z.val
  have he := hu'.trans hb
  have hp := hv.trans ha
  have hr' := reach_bound P.odd.pos r i x i (Nat.le_succ i)
  have hq : 0 ≤ Abstract.reach P.L ‖x‖ i := by unfold Abstract.reach; positivity
  have hq' : 0 ≤ reachPrice r := by unfold reachPrice; positivity
  refine h.trans (le_trans ?_ (show 4 * reachPrice r * a * Abstract.reach P.L ‖x‖ i * e ≤ _
    by gcongr))
  calc
    _ ≤ 4 * (reachPrice r * Abstract.reach P.L ‖x‖ i) * e * a := by gcongr
    _ = _ := by ring

end Frame
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
