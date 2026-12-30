import ConformalPhi4.Point.LocalProbe
import ConformalPhi4.Point.ShortProbe

/-! 每一层把平移探针移回原点。右端只涉及中心轨道，
不依赖裸点在格内或格间的位置。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical BMS Dynamics FSp
open Dynamics.Frame EndPoint
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B M : ℝ} {A : D.Dynamics P ε} {f : Test} {n r : ℕ}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P} {ν : Law}
  {y : Blk} {z : E3} {x : R3}

lemma anchor_origin (P : Plan N) (n : ℕ) : Initial.anchorAt P.L Δ₀ n = Δ₀ := by
  induction n with
  | zero => rfl
  | succ n h => rw [Initial.anchor_step,h,parent_origin]

lemma centered_moving (u : MovingPath F Δ₀ 0) (n : ℕ) :
    (u.v n).value.val =
      Initial.propagate A g m 0 0 (wickData A g m 0 Δ₀ 0 .linear) n := by
  induction n with
  | zero =>
    rw [u.initial,MovingState.start_val,(u.site 0).value]
    rfl
  | succ i ih =>
    have he : (u.v i).adjustment (u.site (i+1)) = 0 := by
      refine sum_eq_zero fun X hx => ?_
      have hx' : X ∈ Flow.sm P.L Δ₀ := by rwa [anchor_origin] at hx
      have hy : Initial.nextRegion P.L X = {Initial.anchorAt P.L Δ₀ (i+1)} := by
        rw [Initial.nextRegion,cover,Projection.center_cover P.odd P.L180 hx',image_singleton,
          anchor_origin]
        exact congrArg singleton (parent_origin P)
      rw [hy,(u.site (i+1)).value,F.critical.collect_single,sub_self,smul_zero]
    have hs := (u.exact_step i).exact_step
    rw [he,add_zero,advance,ih] at hs
    refine hs.symm.trans ?_
    rw [Initial.propagate,source_empty,Nat.zero_add,Projection.rename_apply]

def localTrial (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Test)
    (hf : HasCompactSupport f) (z : E3) :=
  localReading A g m n 3 (euclid z) (Initial.recenter f hf (-euclid z))

lemma trial_mem (s : LinearSite A g m n y z) :
    y ∈ Initial.boxAt (euclid z) 3 := by
  have h := s.lev
  rw [show y = Blk.mk 0 y.pos from Blk.ext h rfl]
  exact (Initial.TestAt.member (R := 1) (by norm_num) rfl s.inside
    (by simp : dist (euclid z) (euclid z) ≤ 1+1))

variable (d : WardCase F U ν) (hf : Initial.BoundedTest 1 M f)

include hf in
lemma trial_at (z : E3) : Initial.TestAt (euclid z) 1 M (Initial.recenter f hf.compact (-euclid z)) := by
  simpa only [neg_neg] using Initial.recenter_test hf (-euclid z)

include d hf in
lemma trial_den (n : ℕ) (z : E3) :
    1 ≤ floorPrice D 1 M *
      |(denHere A g m n 3 (euclid z) (Initial.recenter f hf.compact (-euclid z))).re| := by
  have h := d.floor hf (r := 3) (by norm_num) n 0 (-euclid z)
  rw [neg_neg] at h
  exact h

include d hf in
lemma trial_bound (s : LinearSite A g m n y z) (v : A.V y) :
    |localTrial A g m n f hf.compact z v.val| ≤ probeNorm D P 1 M 3 * A.combined v :=
  local_bound d (trial_at hf z) (by norm_num) (trial_mem s) (trial_den d hf n z) v

include d hf in
lemma trial_true (u : MovingPath F y z) (n : ℕ) :
    localTrial A g m n f hf.compact (location P z n) (u.v n).value.val =
      onePoint (d.data.gaussian n 0) (weightAt D (scalingDimension ε) g m P.L n 0 f) id 0 := by
  let x := -euclid (location P z n)
  have ht := trial_at hf (location P z n)
  refine (moving_read d u ht.bounded.compact (ht.encloses (by norm_num))
    (trial_mem (u.site n))).trans ?_
  apply congrArg (limUnder atTop)
  funext q
  have h := translate_sample P.odd.pos (d.data.law n 0 q) g m hf.compact x
    (fun φ => (φ:E3 → ℝ) z) (ev_meas_at _)
  have hp := pow_pos (zero_lt_one.trans P.L1) n
  have hz : z + (P.L:ℝ)^n • x.ofLp = 0 := by
    change z + (P.L:ℝ)^n • -location P z n = 0
    rw [location_eq,smul_neg,smul_inv_smul₀ hp.ne',add_neg_cancel]
  simp only [Function.comp_def,translate_apply,hz] at h
  exact h

theorem PointCase.trial_uniform (p : PointCase F U ν) (hf : Initial.BoundedTest 1 M f) :
    ∃ K ≥ (0:ℝ), ∀ {y z} (u : MovingPath F y z) (n : ℕ),
      |localTrial A g m n f hf.compact (location P z n) (u.v n).value.val| ≤
        K * (Wick.rate P.L ε .linear)^n := by
  obtain ⟨u₀⟩ := moving_path p.ctx p.wide (y := Δ₀) rfl Projection.origin_cube
  obtain ⟨K,hK,h⟩ := p.amplitude
  have hp := probeNorm_pos D P 1 hf.2.1 3
  refine ⟨probeNorm D P 1 M 3 * K,by positivity,?_⟩
  intro y z u n
  obtain ⟨v,hv,hb⟩ := h n
  have hc : A.combined (u₀.v n).value ≤ Anchored.size v := by
    apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg _ _)).mp
    rw [combined_eq,Anchored.size_eq,centered_moving,hv]
    exact PairPlan.mixed_le F.small _
  rw [trial_true p.toWardCase hf,← trial_true p.toWardCase hf u₀ n,mul_assoc,(rates P ε).1]
  exact (trial_bound p.toWardCase hf (u₀.site n) (u₀.v n).value).trans
    (mul_le_mul_of_nonneg_left (hc.trans hb) hp.le)

end
end ConformalPhi4.Limit
