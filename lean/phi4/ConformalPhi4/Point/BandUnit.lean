import ConformalPhi4.Point.InitialBand

/-! 对支在中心块的特定源，未位移单位可在任意深度改用单块单位。
通过有限体积密度取极限，避免比较两种单位的原始聚合物系数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Dynamics FSp Limit
open Dynamics.Frame Tiling
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B t J : ℝ} {A : D.Dynamics P ε} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B} {ν : Law}

theorem fixed_located (D : DCutoff) (t : ℝ) :
    Located {Δ₀} (fixedTest D t ∘ euclid) := by
  have hf := (Initial.encloses_blocks (r := 3) (by norm_num) (fixed_support D t)).located (fixed_cs D t)
  refine ⟨hf.1,fun x hx => ⟨_,Finset.mem_singleton_self _,mem_cube.mpr fun i => ?_⟩⟩
  have hy : ‖euclid x‖ ≤ 1/2 := le_of_not_gt fun h =>
    hx (mul_eq_zero_of_right t (D.support (euclid x) (by linarith)))
  simp only [Δ₀,Pi.zero_apply,Int.cast_zero,sub_zero]
  exact (PiLp.norm_apply_le (euclid x) i).trans hy

theorem unit_value (d : WardCase F U ν) (n l : ℕ) {X : Finset Blk} (hX : IsPoly P.L 0 X)
    {j : E3 → ℝ} (hj : Located X j) (hc : Located {Δ₀} j) :
    finalValue A g μ n l j (EndPoint.unitMark A g μ n X) =
      result A g μ n l j (F.unitR n) := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨room,rt,he,_⟩ := d.ready
  have hb := Wick.single_poly P.L (show Δ₀.lev = 0 from rfl)
  have h₁ := eval_one room rt he F.critical n l (unit_before room.toRoom F.critical n hX).fits hj
  have h₂ := eval_one room rt he F.critical n l (unit_before room.toRoom F.critical n hb).fits hc
  have h := Evaluates.eq rt F.critical h₁ h₂ (by
    filter_upwards with a _ φ _
    exact (density_unit A g μ n X j φ).trans (density_unit A g μ n {Δ₀} j φ).symm)
  rw [price_eq,result,propagated_eq,F.unit_data]
  exact congrArg Complex.re h

theorem plain_result (d : WardCase F U ν) (n l : ℕ) (t : ℝ)
    (v : A.RealV) (hv : v.val.val = advance A g μ n (fixedTest D t ∘ euclid)
      (EndPoint.unitMark A g μ n (EndPoint.blocks 3))) :
    result A g μ (n+1) l (coarseSource D P ε t) v =
      result A g μ n (l+1) (fixedTest D t ∘ euclid) (F.unitR n) := by
  have hj := (Initial.encloses_blocks (r := 3) (by norm_num) (fixed_support D t)).located (fixed_cs D t)
  rw [← unit_value d n (l+1) (blocks_poly P.odd.pos 3) hj (fixed_located D t),result,hv,
    finalValue,propagate_first,show n + (l+1) = n+1+l by omega]
  rfl

private lemma split_linear {X : Type} [AddCommGroup X] [Module ℝ X]
    (L : X →ₗ[ℝ] ℝ) (a b c u z : X) (h : L b = L (c + u)) (h' : L c = L z) :
    L a = L z + L (a-b+u) := by
  rw [map_add] at h
  rw [map_add,map_sub,h,h']; ring

theorem split_band (d : WardCase F U ν) (n l : ℕ) (ht : |t| ≤ 1) (v w : A.RealV)
    (hv : v.val.val = bandOutput A g μ n t)
    (hw : w.val.val = advance A g μ n (fixedTest D t ∘ euclid)
      (EndPoint.unitMark A g μ n (EndPoint.blocks 3)))
    (Q : F.Change n (fixedTest D t ∘ euclid) (sourceBound U.src (sourceMass D))) :
    bracket D P ε d.data.vol n (l+1) t =
      F.centeredValue (n+1) (coarseSource D P ε t) (v-w+Q.map (F.unitR n)) l := by
  obtain ⟨R,hR⟩ := F.remaining d.ctx.links.input d.ctx.ready d.ctx.small (sourceMass_nn D)
    (coarse_located D P ε t).1 (coarse_mass A ht) (n+1) l
  rw [band_eq d n l t v hv,centeredValue,← hR,← hR,← hR]
  refine split_linear (X := A.RealV) R v w (F.freeR n (F.unitR n)) _ _ ?_ ?_
  · rw [hR,hR,plain_result d n l t w hw,F.result_step Q]; rfl
  rw [hR,hR]
  exact d.ctx.links.units.preserve n l _ (coarse_located D P ε t)

end
end ConformalPhi4.Point
