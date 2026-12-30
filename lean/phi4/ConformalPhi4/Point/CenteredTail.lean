import ConformalPhi4.Point.MovingDetector

/-! 两个标记进入中心块后的全速度差分。共同平移构型可将
待移动的第一个点放在原点，另一个点随粗化进入中心块。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Limit.PointCase
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Tiling
open Dynamics.Frame Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5800
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {ν : Law}
  {F : Dynamics.Frame A g m C B} {U : PairPlan P}
  {k : ℕ} {x y : Blk} {z t : E3}

lemma stays_center (h : Initial.anchorAt P.L y k = Δ₀) (i : ℕ) :
    Initial.anchorAt P.L y (k+i) = Δ₀ := by
  induction i with
  | zero => exact h
  | succ i ih => rw [← Nat.add_assoc,Initial.anchor_step,ih,parent_origin]

def atCenter (u : MovingPath F y z) (h : Initial.anchorAt P.L y k = Δ₀) : A.RealV :=
  ⟨A.move h (u.v k).value,show Reality.RealData _ by
    rw [move_val]; exact (u.v k).value_real⟩

lemma center_value (u : MovingPath F y z) (h : Initial.anchorAt P.L y k = Δ₀) :
    (atCenter u h).val.val = (u.v k).value.val := move_val ..

lemma center_odd (u : MovingPath F y z) (h : Initial.anchorAt P.L y k = Δ₀) :
    oddMark (atCenter u h) := by rw [oddMark,center_value]; exact (u.v k).value_odd

lemma center_step (u : MovingPath F y z) (h : Initial.anchorAt P.L y k = Δ₀)
    (h' : Initial.anchorAt P.L y (k+1) = Δ₀) :
    atCenter u h' = F.freeR k (atCenter u h) := by
  have he : (u.v k).adjustment (u.site (k+1)) = 0 := by
    refine sum_eq_zero fun X hx => ?_
    have hx' : X ∈ Flow.sm P.L Δ₀ := by rwa [h] at hx
    have hy : Initial.nextRegion P.L X = {Initial.anchorAt P.L y (k+1)} := by
      rw [Initial.nextRegion,cover,Projection.center_cover P.odd P.L180 hx',image_singleton,h']
      exact congrArg singleton (parent_origin P)
    rw [hy,(u.site (k+1)).value,F.critical.collect_single,sub_self,smul_zero]
  have hs := (u.exact_step k).exact_step
  rw [he,add_zero] at hs
  apply Subtype.ext
  apply Subtype.ext
  rw [center_value,F.free_formula,center_value]
  exact hs.symm

variable (d : PointCase F U ν)
  {v : ℕ → A.RealV} (hv : ∀ n, oddMark (v n)) (hs : ∀ n, v (n+1) = F.freeR (k+n) (v n))

include d hv hs in
lemma later_decay {K : ℝ} (hK : 0 ≤ K)
    (hdet : ∀ i, |d.detector (k+i) (v i)| ≤ K * (Wick.rate P.L ε .linear / 2)^(k+i))
    (i : ℕ) :
    A.combined (v i).val ≤ (1 + readPrice P .linear) *
      (pointRem P ε ^ i * A.combined (v 0).val) := by
  let b := Wick.rate P.L ε .linear
  have hb : 0 < b := d.gap.1.pos
  choose step ht he using fun n => F.odd_split d.wide (k+n) (v n) (hv n)
  let a : ℕ → ℝ := Nat.rec 0 step
  let r := fun i => A.combined (v i - a i • F.wickVector .linear (k+i)).val
  have o : Point.OddOrbit b (pointLoss P B ε) (columnPrice P C B .linear * ε)
      (ε^(1/3:ℝ)) a r := by
    refine ⟨d.gap.1,fun _ => combined_nn _,fun j => ht j (a j),fun j => ?_⟩
    unfold r
    rw [hs j,← Nat.add_assoc]
    exact he j (a j)
  obtain ⟨c,hc,hd⟩ := d.calibrated_detector
  have h (n : ℕ) : ε^(1/3:ℝ) * |a n| ≤ r n + c*(K*(b/2)^k) * (b/2)^n := by
    refine (hd (k+n) (v n) (a n)).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (hdet n) hc.le).trans_eq (by unfold b; rw [pow_add]; ring)
  obtain ⟨hr,ha⟩ := o.fast (by positivity) h i
  have hz : r 0 = A.combined (v 0).val := by simp [r,a]
  have hq := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg o.gap.hn o.gap.dn) d.gap.2 i) (o.nn 0)
  rw [hz] at hq hr ha
  have h' : A.combined (v i).val ≤ r i + |a i| * readPrice P .linear :=
    size_from_error F (fun _ => v i) (fun _ => a i) (k+i)
  refine h'.trans ?_
  rw [add_mul,one_mul,mul_comm (readPrice _ _)]
  exact add_le_add (hr.trans hq)
    (mul_le_mul_of_nonneg_right (ha.trans hq) (readPrice_pos _ _).le)

include d in
theorem arrived_decay (u : MovingPath F x z) (w : MovingPath F y t)
    (hx : Initial.anchorAt P.L x k = Δ₀) (hy : Initial.anchorAt P.L y k = Δ₀) (i : ℕ) :
    let v := fun j => atCenter u (stays_center hx j) - atCenter w (stays_center hy j)
    A.combined (v i).val ≤ (1+readPrice P .linear) *
      (pointRem P ε ^ i * A.combined (v 0).val) := by
  intro v
  obtain ⟨K,hK,h⟩ := d.arrived_half (euclid z) (euclid t)
  have ho (j) : oddMark (v j) := by
    simpa only [one_smul] using (center_odd u (stays_center hx j)).sub_smul
      (center_odd w (stays_center hy j)) 1
  have hs (j) : v (j+1) = F.freeR (k+j) (v j) := by
    unfold v
    rw [center_step u (stays_center hx j),center_step w (stays_center hy j)]
    have lin {E : Type} [AddCommGroup E] [Module ℝ E] (T : E →ₗ[ℝ] E) (a b : E) :
        T (a-b) = T a - T b := map_sub T a b
    with_reducible exact (lin (E := A.RealV) (F.freeR (k+j)) _ _).symm
  exact d.later_decay ho hs hK (fun j => h (k+j)
    ⟨x,u,center_value u (stays_center hx j)⟩ ⟨y,w,center_value w (stays_center hy j)⟩) i

end
end ConformalPhi4.Limit.PointCase
