import ConformalQFT.BridgeOrbit
import ConformalPhi4.WardBulkTrack

/-! Completeness in the box coordinates, including the closed support,
reflection and reality conditions on the weighted kernel data. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200
set_option Elab.async false

namespace Pass

lemma data_ae {u : ℕ → KernelData} {w : KernelData} (hu : Tendsto u atTop (𝓝 w)) (p : Fin 3) :
    ∀ᵐ x : R3, Tendsto (fun n => u n p x) atTop (𝓝 (w p x)) := by
  have h (n) : ∀ᵐ x : R3, dist (u n p x) (w p x) ≤ ‖u n - w‖ := by
    let a := u n p - w p
    have hb : ∀ᵐ x : R3, ‖a x‖ ≤ ‖a‖ := by
      simpa only [Lp.norm_def,lpNorm,if_pos (Lp.aestronglyMeasurable a)] using
        ae_le_lpNorm_exponent_top (Lp.memLp a)
    filter_upwards [hb,Lp.coeFn_sub (u n p) (w p)] with x hx he
    rw [dist_eq_norm,← Pi.sub_apply,← he]
    exact hx.trans (norm_le_pi_norm (u n-w) p)
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hx (tendsto_iff_norm_sub_tendsto_zero.mp hu)

lemma kernels_closed : IsClosed (kernelSpace : Set KernelData) := by
  refine IsSeqClosed.isClosed fun u w hu hw => ?_
  choose v hv using (show ∀ n, ∃ v : WeightedKernels, v.data = u n from hu)
  have ht : Tendsto (fun n => (v n).data) atTop (𝓝 w) := by simpa only [hv] using hw
  refine ⟨⟨w,?_,?_⟩,rfl⟩
  · intro p
    filter_upwards [data_ae ht p,ae_all_iff.mpr fun n => (v n).supported p] with x hx he h
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n => (he n h).symm)
  intro i p
  filter_upwards [(reflectCoord_qmp i).ae (data_ae ht p),data_ae ht p,
    ae_all_iff.mpr fun n => (v n).symmetric i p] with x hx hy he
  exact tendsto_nhds_unique hx (hy.congr fun n => (he n).symm)

lemma real_closed : IsClosed (realKernelSpace : Set kernelSpace) := by
  refine IsSeqClosed.isClosed fun u w hu hw p => ?_
  have ht : Tendsto (fun n => (u n).val) atTop (𝓝 w.val) := continuous_subtype_val.tendsto _ |>.comp hw
  filter_upwards [data_ae ht p,ae_all_iff.mpr fun n => (show RealKernelData (u n).val from hu n) p]
    with x hx he
  exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hx)
    (tendsto_const_nhds.congr fun n => (he n).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma box_dist {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : RG) (x y : BMS.State E W) :
    dist (ofState s.a s.b s.r s.cw x) (ofState s.a s.b s.r s.cw y) =
      nrm s.a s.b s.r s.cw (x-y) := by
  have h : ofState s.a s.b s.r s.cw (x-y) =
      ofState s.a s.b s.r s.cw x - ofState s.a s.b s.r s.cw y := by
    simp only [ofState,Prod.fst_sub,Prod.snd_sub,sub_div,smul_sub,Prod.mk_sub_mk]
  exact (dist_eq_norm _ _).trans ((congrArg norm h.symm).trans (norm_ofState s.rp s.wp _))

lemma box_complete (s : RG) [CompleteSpace E] (x : ℕ → BMS.State E realKernelSpace)
    (h : ∀ δ > (0:ℝ), ∃ k, ∀ m, nrm s.a s.b s.r s.cw (x (k+m) - x k) < δ) :
    ∃ v, Tendsto (fun n => nrm s.a s.b s.r s.cw (x n-v)) atTop (𝓝 0) := by
  let _ : CompleteSpace kernelSpace := kernels_closed.completeSpace_coe
  let _ : CompleteSpace realKernelSpace := real_closed.completeSpace_coe
  let z := fun n => ofState s.a s.b s.r s.cw (x n)
  have hc : CauchySeq z := by
    refine Metric.cauchySeq_iff'.mpr fun δ hδ => ?_
    obtain ⟨k,hk⟩ := h δ hδ
    refine ⟨k,fun n hn => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (box_dist s _ _).trans_lt (hk m)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨toState s.a s.b s.r s.cw w,?_⟩
  simp only [← box_dist s,ofState_toState s.ap.ne' s.bp.ne' s.rp.ne' s.wp.ne']
  exact tendsto_iff_dist_tendsto_zero.mp hw

end Pass

theorem trajectory_limit {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
    {D : DCutoff} {ε : ℝ} (A : D.Dynamics P ε) (y : A.S.rg.Point) (hy : A.stays y) :
    ∃ v : A.S.rg.Point, Tendsto (fun n => A.S.rg.size (A.J.flow.f^[n] y - v)) atTop (𝓝 0) := by
  refine @Pass.box_complete A.S.rg.Rem _ _ A.S.rg A.bulk_traces.complete
    (fun n => A.J.flow.f^[n] y) (fun δ hδ => ?_)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [A.small.half] :
    0 ≤ 1-ε) (sub_lt_self _ A.small.pos)).mul_const (1/2)
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact ⟨k,fun m => (A.tail hy hy k m).trans_lt hk⟩

end
end ConformalQFT.Lattice.Bridge
