import ConformalPhi4.Point.Curve

/-! 在有统一六阶球界的极限律上沿任意公共紧支光滑曲线求导。
误差估计采用 Limit.lap_scale_error 中的两侧凸性估计。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Point.Curve
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Limit
open Abstract (lap HasExp)

variable {F G : ℝ → Test} {v : Law} [IsProbabilityMeasure v]

lemma taylor (hF : Curve F) (hG : Curve G)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t) (t : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℝ, |h| ≤ 1 →
      Near (M*h^2) (F (t+h)) (F t + h • G t) := by
  obtain ⟨H,hH,hd'⟩ := hG.derivative
  obtain ⟨_,M,hM,hb⟩ := (hH.tests (isCompact_closedBall t 1)).bounds
  refine ⟨M,hM,fun h hh a ha x => ?_⟩
  rw [show raw (F t + h • G t) = raw (F t) + h • raw (G t) from rfl,map_add,map_smul]
  simp only [pa_wd]
  refine deriv_error (fun s => hF.word_deriv hG hd (wd a) s x)
    (fun s => hG.word_deriv hH hd' (wd a) s x) hM.le (fun s hs => ?_) hh
  rw [← pa_wd]
  exact (hb _ (Set.mem_image_of_mem _ hs)).1.2.2 a ha x

theorem laplace_error (hF : Curve F) (hG : Curve G)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t)
    (hv : HasExp v) (hb : LapBound v) (t : ℝ) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ),
      |lap v (F (t+h)) - lap v (F t) - h * mixedMoment v (F t) (G t)| ≤ C*h^2 := by
  let K := Metric.closedBall t 1
  have ht : t ∈ K := Metric.mem_closedBall_self zero_le_one
  have hc : IsCompact K := isCompact_closedBall _ _
  have hs := (hF.tests hc).lines (hG.tests hc)
  obtain ⟨R,M,hM,hb'⟩ := hs.bounds
  obtain ⟨B,hB⟩ := hb R M hM.le
  obtain ⟨B',hB'⟩ := hb R (M+1) (by positivity)
  obtain ⟨D,hD,hE⟩ := hF.taylor hG hd t
  refine ⟨D*B'+(B+B),?_⟩
  have hl : Tendsto (fun h : ℝ => D*h^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun h : ℝ => D*h^2) by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  have hu : ∀ᶠ h in 𝓝[≠] (0:ℝ), |h| ≤ 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) one_pos)]
      with h hh using (by simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp hh).le)
  filter_upwards [hu,hl.eventually_le_const zero_lt_one,self_mem_nhdsWithin] with h hh he hn
  have hp : 0 < D*h^2 := mul_pos hD (sq_pos_of_ne_zero (show h ≠ 0 from hn))
  have ht' : t+h ∈ K := Metric.mem_closedBall.mpr (by rw [Real.dist_eq,add_sub_cancel_left]; exact hh)
  have hu' : BoundedTest R M (F (t+h)) :=
    (hb' _ ⟨_,mem_image_of_mem F ht',_,mem_image_of_mem G ht,0,by norm_num,
      by rw [zero_smul,add_zero]⟩).1
  have hk (c : ℝ) (hc' : |c| ≤ 3) : BoundedTest R M (F t + c • G t) :=
    (hb' _ ⟨_,mem_image_of_mem F ht,_,mem_image_of_mem G ht,c,hc',rfl⟩).1
  have hk' := hk h (hh.trans (by norm_num))
  have hx (g) (hg : BoundedTest R (M+1) g) := (hB' g hg).2
  have h₁ := lap_near hv hx hu' hk' hp he (hE h hh)
  have h₂ := lap_near hv hx hk' hu' hp he (hE h hh).symm
  have h₃ := lap_error hv (hF.compact t) (hG.compact t)
    (fun c hc' => (hB _ (hk c hc')).2) hh
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem laplace_deriv (hF : Curve F) (hG : Curve G)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t)
    (hv : HasExp v) (hb : LapBound v) (t : ℝ) :
    HasDerivAt (fun s => lap v (F s)) (mixedMoment v (F t) (G t)) t := by
  obtain ⟨C,hC⟩ := hF.laplace_error hG hd hv hb t
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun h : ℝ => C*|h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun h : ℝ => C*|h|) by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hC,self_mem_nhdsWithin] with h hh hn
  have hn' : h ≠ 0 := hn
  rw [smul_eq_mul,Real.norm_eq_abs,show ∀ a b : ℝ,
    h⁻¹*a-b = h⁻¹*(a-h*b) from fun _ _ => by field_simp,abs_mul,abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr hn')]
  refine hh.trans_eq ?_
  rw [mul_left_comm,← sq,sq_abs]

end
end ConformalPhi4.Point.Curve
