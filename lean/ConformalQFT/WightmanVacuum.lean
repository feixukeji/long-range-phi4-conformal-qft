import ConformalQFT.WightmanWeak
import ConformalQFT.EuclideanAxioms

/-! Weak clustering for a spatial translation in the cyclic Hilbert
space. Invariance under that one subgroup already forces a vector to
be proportional to the vacuum. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {x : Sites n} {y : Sites m}

lemma axis_escape : Tendsto (fun t : ℝ => t • e₁) atTop (cocompact R3) := by
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_smul,e₁] using (tendsto_abs_atTop_atTop (G := ℝ))

lemma axis_time (t : ℝ) : (t • e₁) 0 = 0 := by simp

lemma space_real {a : R3} (ha : a 0 = 0) : realPt a = wick a := by
  funext i; fin_cases i <;> simp [realPt,wick,ha]

lemma space_buffer {a : R3} (ha : a 0 = 0) (hx : x ∈ euclideanBuffer n 0) :
    (fun i => x i+a) ∈ euclideanBuffer n 0 := by
  simpa only [euclideanBuffer,mem_ofPred,PiLp.add_apply,ha,add_zero] using hx

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ∈ Ioo (1/50:ℝ) 1) (hn : NearestNeighborBound Δ S) (hg : Radial.Spectrum Δ S)
include hi hc hv he hd

lemma space_point {a : R3} (ha : a 0 = 0) (hx : x ∈ euclideanBuffer n 0) :
    evolve V (realPt a) (point V x) = point V (fun i => x i+a) := by
  have h : offset (realPt a) (rotate x) = rotate (fun i => x i+a) := by
    funext i
    simp [space_real ha,offset,rotate,wick_add,add_comm]
  have h' := packet_shift hi hc hv he hd.2.le (realPt_closed a) (z := rotate x) (wick_buffer.mpr hx)
  rw [h] at h'
  exact h'.symm

include hn hg
lemma cluster_points (hx : x ∈ euclideanBuffer n 0) (hy : y ∈ euclideanBuffer m 0) :
    Tendsto (fun t : ℝ => ⟪point V x,evolve V (realPt (t • e₁)) (point V y)⟫_ℂ) atTop
      (𝓝 ⟪point V x,(S m y : ℂ) • V emptyWord⟫_ℂ) := by
  have h₀ := (show (0:ℝ) < 1/50 by norm_num).trans hd.1
  have hX := (euclidean_conf le_rfl hx).1
  have hY := (euclidean_conf le_rfl hy).1
  have hθ : timePlane.θ ∘ x ∈ Conf (Fin n) R3 := timePlane.involutive.injective.comp hX
  have h := (Radial.points_cluster hi hc hd hn (empty_value hc) (one_point h₀ hi hc) hg
    n m _ _ hθ hY).comp axis_escape
  have hx' : S n (timePlane.θ ∘ x) = S n x := by
    simpa only [add_zero,Function.comp_def,← flip_theta] using!
      euclidean hi hc n timePlane.linear 0 x hX
  rw [hx'] at h
  rw [inner_smul_right,← inner_conj_symm (point V x) (V emptyWord),
    vacuum_point hi hc hv he hd.2.le (euclidean hi hc) hx,Complex.conj_ofReal,mul_comm,
    ← Complex.ofReal_mul]
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr fun t => ?_
  rw [space_point hi hc hv he hd (axis_time t) hy,point_inner hi hc he hv hx
    (space_buffer (axis_time t) hy)]
  rfl

lemma cluster_cyclic {v : H} (hm : v ∈ cyclic V) (hy : y ∈ euclideanBuffer m 0) :
    Tendsto (fun t : ℝ => ⟪v,evolve V (realPt (t • e₁)) (point V y)⟫_ℂ) atTop
      (𝓝 ⟪v,(S m y : ℂ) • V emptyWord⟫_ℂ) := by
  refine weak_closure (C := ‖point V y‖) (fun t => ?_)
    (point_span hi hc hv he hd.2.le hm) ?_
  · exact ((evolve V _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (evolve_norm ..))
  rintro _ ⟨n,x,hx,rfl⟩
  exact cluster_points hi hc hv he hd hn hg hx hy

theorem vacuum_unique {v : H} (hm : v ∈ cyclic V)
    (hfix : ∀ a, evolve V (realPt a) v = v) :
    v = ⟪V emptyWord,v⟫_ℂ • V emptyWord := by
  apply sub_eq_zero.mp
  refine point_total hi hc hv he hd.2.le ((cyclic V).sub_mem hm ((cyclic V).smul_mem _
    (vacuum_mem hi hc hv he hd.2.le))) ?_
  intro k u hu
  have h : ⟪v,point V u⟫_ℂ = ⟪v,(S k u : ℂ) • V emptyWord⟫_ℂ := by
    refine tendsto_nhds_unique ?_ (cluster_cyclic hi hc hv he hd hn hg hm hu)
    refine tendsto_const_nhds.congr fun t => ?_
    have hr (a : R3) : reflectZ (realPt a) = realPt (-a) := by
      funext i; simp [reflectZ,realPt]
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      evolve_star hi hc hv (realPt_closed _),hr,hfix]
  rw [inner_sub_left,h,inner_smul_left,inner_smul_right,inner_conj_symm,
    vacuum_point hi hc hv he hd.2.le (euclidean hi hc) hu,mul_comm,sub_self]

end
end ConformalQFT.Spacetime.Wick
