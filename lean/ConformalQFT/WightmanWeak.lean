import ConformalQFT.WightmanCyclic

/-! The closed span of time-ordered Euclidean configurations contains
the cyclic subspace. Uniformly bounded vectors can therefore be tested
for weak convergence on just these configurations. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1150000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma weak_closure {ι : Type} {l : Filter ι} {A : Set H} {F : ι → H} {v w : H}
    {C : ℝ} (hb : ∀ i, ‖F i‖ ≤ C) (hv : v ∈ (Submodule.span ℂ A).topologicalClosure)
    (ht : ∀ u ∈ A, Tendsto (fun i => ⟪u,F i⟫_ℂ) l (𝓝 ⟪u,w⟫_ℂ)) :
    Tendsto (fun i => ⟪v,F i⟫_ℂ) l (𝓝 ⟪v,w⟫_ℂ) := by
  have h (u) (hu : u ∈ Submodule.span ℂ A) :
      Tendsto (fun i => ⟪u,F i⟫_ℂ) l (𝓝 ⟪u,w⟫_ℂ) := by
    induction hu using Submodule.span_induction with
    | mem u hu => exact ht u hu
    | zero => simp only [inner_zero_left]; exact tendsto_const_nhds
    | add _ _ _ _ h₁ h₂ => simp only [inner_add_left]; exact h₁.add h₂
    | smul a _ _ h₁ => simp only [inner_smul_left]; exact h₁.const_mul _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := |C|+‖w‖+1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨u,hu,hvu⟩ := Metric.mem_closure_iff.mp hv (ε/3/B) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hB] at hvu
  have h₁ (z : H) (hz : ‖z‖ ≤ B) : dist ⟪v,z⟫_ℂ ⟪u,z⟫_ℂ < ε/3 := by
    rw [dist_eq_norm,← inner_sub_left]
    exact (norm_inner_le_norm ..).trans_lt
      ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt hvu)
  filter_upwards [Metric.tendsto_nhds.mp (h u hu) (ε/3) (by positivity)] with i hi
  have h₂ := h₁ (F i) (by unfold B; linarith [hb i,le_abs_self C,norm_nonneg w])
  have h₃ := h₁ w (by unfold B; linarith [abs_nonneg C])
  rw [dist_comm] at h₃
  exact (dist_triangle4 _ ⟪u,F i⟫_ℂ ⟪u,w⟫_ℂ _).trans_lt (by linarith)

variable [CompleteSpace H] {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {V : Word → H} {v : H}

def euclideanSet (V : Word → H) : Set H :=
  {v | ∃ n, ∃ x ∈ euclideanBuffer n 0, point V x = v}

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma point_span (hm : v ∈ cyclic V) : v ∈ (Submodule.span ℂ (euclideanSet V)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro w hw
  have h (n) (x : Sites n) (hx : x ∈ euclideanBuffer n 0) : ⟪w,point V x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hw _ (Submodule.subset_span ⟨n,x,hx,rfl⟩)
  have ht (n) : EqOn (fun z : Points n => ⟪w,packet V z⟫_ℂ) (fun _ => 0) (buffer n 0) :=
    buffer_identity (fun _ ha => ((innerSL ℂ w).analyticAt _).comp (packet_analytic hi hc he hv hd n _ ha))
      analyticOnNhd_const (h n)
  have hh := products_of_packet_orthogonal hi hc hv he hd (v := w) (fun n _ hz => ht n hz)
  unfold cyclic at hm
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal] at hm
  refine hm _ ((Submodule.mem_orthogonal' _ _).mpr ?_)
  intro u hu
  induction hu using Submodule.span_induction with
  | mem _ hu => obtain ⟨a,rfl⟩ := hu; exact hh a
  | zero => exact inner_zero_right _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,add_zero]
  | smul _ _ _ h₁ => rw [inner_smul_right,h₁,mul_zero]

lemma vacuum_point (h1 : E1 S) {n : ℕ} {x : Sites n} (hx : x ∈ euclideanBuffer n 0) :
    ⟪V emptyWord,point V x⟫_ℂ = (S n x : ℂ) := by
  have h := scalar_wick hi hc hv he hd h1 (euclidean_conf le_rfl hx).2.2
  rw [scalar_packet hi hc hv he hd (wick_buffer.mpr hx)] at h
  exact h

end
end ConformalQFT.Spacetime.Wick
