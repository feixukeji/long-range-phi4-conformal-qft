import ConformalQFT.WightmanDenseTube

/-! Restriction to the cyclic Hilbert space. Euclidean ordered point
vectors and boundary products have the same closed linear span. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma total_is_dense [CompleteSpace H] {A : Set H}
    (ht : ∀ v : H, (∀ x ∈ A, ⟪v,x⟫_ℂ = 0) → v = 0) :
    Dense (Submodule.span ℂ A : Set H) := by
  intro y
  change y ∈ (Submodule.span ℂ A).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro v hv
  rw [ht v (fun _ h => (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.subset_span h)),
    inner_zero_left]

variable [CompleteSpace H] {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {V : Word → H}

lemma cyclic_complete (V : Word → H) : CompleteSpace (cyclic V) := (cyclic_closed V).completeSpace_coe

def field (V : Word → H) (u : List Test) : cyclic V := ⟨products V u,products_mem V u⟩

lemma cyclic_total {v : H} (h : v ∈ cyclic V) (ho : ∀ u, ⟪v,products V u⟫_ℂ = 0) :
    v = 0 := by
  have h₁ : v ∈ (Submodule.span ℂ (range (products V)))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hw => obtain ⟨u,rfl⟩ := hw; exact ho u
    | zero => exact inner_zero_right _
    | add _ _ _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,add_zero]
    | smul _ _ _ h₁ => rw [inner_smul_right,h₁,mul_zero]
  unfold cyclic at h
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal] at h
  exact inner_self_eq_zero.mp (h v h₁)

lemma field_dense (V : Word → H) : Dense (Submodule.span ℂ (range (field V)) : Set (cyclic V)) := by
  have := cyclic_complete V
  refine total_is_dense fun v hv => Subtype.ext ?_
  exact cyclic_total v.property (fun u => hv _ (mem_range_self u))

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma products_of_packet_orthogonal {v : H}
    (h : ∀ n, ∀ z ∈ buffer n 0, ⟪v,packet V z⟫_ℂ = 0) (u : List Test) :
    ⟪v,products V u⟫_ℂ = 0 := by
  induction u using List.ofFnRec with
  | h n f =>
    refine tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (product_limit hi hc hv he hd f))
      tendsto_const_nhds ?_
    filter_upwards [Jet.near] with r hr
    rw [rayIntegral,← integral_inner (raised_integrable hi hc hv he hd _ (by simpa using hr.1))]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [inner_smul_right,raised,h _ _ (plane_mem _ (by simpa using hr.1)),mul_zero]
    rfl

lemma point_total {v : H} (hm : v ∈ cyclic V)
    (h : ∀ n, ∀ x ∈ euclideanBuffer n 0, ⟪v,point V x⟫_ℂ = 0) : v = 0 := by
  refine cyclic_total hm (products_of_packet_orthogonal hi hc hv he hd ?_)
  intro n z hz
  exact buffer_identity (F := fun a => ⟪v,packet V a⟫_ℂ)
    (fun _ ha => ((innerSL ℂ v).analyticAt _).comp (packet_analytic hi hc he hv hd n _ ha))
    (analyticOnNhd_const (v := (0:ℂ))) (fun x hx => h n x hx) hz

lemma point_cyclic {n : ℕ} {x : Sites n} (hx : x ∈ euclideanBuffer n 0) : point V x ∈ cyclic V :=
  packet_mem hi hc hv he hd (wick_buffer.mpr hx)

lemma vacuum_mem : V emptyWord ∈ cyclic V := by
  rw [← products_nil hi hc hv he hd]
  exact products_mem _ _

lemma field_tempered (n : ℕ) :
    ∃ W : Kernel n →L[ℂ] (cyclic V), ∀ f : Fin n → Test, ∃ k : Kernel n,
      (∀ x, k x = ∏ i, (f i (x i) : ℂ)) ∧ W k = field V (List.ofFn f) := by
  obtain ⟨L,hL⟩ := boundary_exists hi hc hv he hd n
  have hm (f : Kernel n) : L f ∈ cyclic V := by
    rw [tendsto_nhds_unique (hL f) (boundary_limit hi hc hv he hd f)]
    exact boundary_mem hi hc hv he hd f
  exact ⟨L.codRestrict _ hm,fun f => ⟨tensor f,tensor_apply f,
    Subtype.ext (tendsto_nhds_unique (hL _) (product_limit hi hc hv he hd f))⟩⟩

lemma field_rotation (h1 : E1 S) : WickRotation S (field V) :=
  wick_rotation hi hc hv he hd h1

end
end ConformalQFT.Spacetime.Wick
