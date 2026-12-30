import ConformalQFT.WightmanSeeds

/-! In the cyclic space the point vectors from any nonempty open patch
in each word length form a total family. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1250000
attribute [local instance] cyclic_complete

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {z : Points n} {δ : ℝ}

def state (V : Word → H) (z : Points n) : cyclic V :=
  (cyclic V).orthogonalProjectionOnto (packet V z)

def transformed (V : Word → H) (Δ : ℝ) (A : Motion) (z : Points n) : cyclic V :=
  multiplier Δ (extend A) z • state V (mapped (extend A) z)

abbrev Index (δ : ℝ) := Σ n, ↥(core n δ)

def source (V : Word → H) (q : Index δ) : cyclic V := state V q.2.val
def target (V : Word → H) (Δ : ℝ) (A : Motion) (q : Index δ) : cyclic V :=
  transformed V Δ A q.2.val

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma state_val (hz : z ∈ buffer n 0) : (state V z : H) = packet V z := by
  let v : cyclic V := ⟨packet V z,packet_mem hi hc hv he hd hz⟩
  exact congrArg Subtype.val ((cyclic V).orthogonalProjectionOnto_mem_subspace_eq_self v)

lemma state_analytic (n : ℕ) : AnalyticOnNhd ℂ (state V) (buffer n 0) :=
  fun _ h => ((cyclic V).orthogonalProjectionOnto.analyticAt _).comp
    (packet_analytic hi hc he hv hd n _ h)

lemma state_empty (z : Points 0) : state V z = field V [] := by
  apply Subtype.ext
  change (state V z : H) = products V []
  rw [state_val hi hc hv he hd (show z ∈ buffer 0 0 from
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩),products_nil hi hc hv he hd,packet_empty hi hc he hv]

lemma state_total {v : cyclic V}
    (ht : ∀ n, ∃ z ∈ buffer n 0, ∀ᶠ w in 𝓝 z, ⟪v,state V w⟫_ℂ = 0) : v = 0 := by
  refine Subtype.ext (cyclic_total v.property (products_of_packet_orthogonal hi hc hv he hd ?_))
  intro n z hz
  obtain ⟨a,ha,h⟩ := ht n
  have hf : AnalyticOnNhd ℂ (fun w : Points n => ⟪v,state V w⟫_ℂ) (buffer n 0) :=
    fun _ hw => ((innerSL ℂ v).analyticAt _).comp (state_analytic hi hc hv he hd n _ hw)
  have hh := hf.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0:ℂ)))
    (convex_buffer n).isPreconnected ha h hz
  rw [← state_val hi hc hv he hd hz]
  exact hh

lemma state_ext {U W : cyclic V ≃ₗᵢ[ℂ] cyclic V}
    (ht : ∀ n, ∃ z ∈ buffer n 0, ∀ᶠ w in 𝓝 z, U (state V w) = W (state V w)) : U = W := by
  have h (v : cyclic V) : U.symm v - W.symm v = 0 := by
    refine state_total hi hc hv he hd fun n => ?_
    obtain ⟨z,hz,h⟩ := ht n
    refine ⟨z,hz,?_⟩
    filter_upwards [h] with w hw
    rw [inner_sub_left,← U.inner_map_map,← W.inner_map_map (W.symm v),
      U.apply_symm_apply,W.apply_symm_apply,hw,sub_self]
  exact LinearIsometryEquiv.symm_bijective.injective
    (LinearIsometryEquiv.ext fun v => sub_eq_zero.mp (h v))

lemma source_dense (hb : Metric.ball pole δ ⊆ upper) (hs : ∀ n, (core n δ).Nonempty) :
    Dense (Submodule.span ℂ (range (source (δ := δ) V)) : Set (cyclic V)) := by
  refine total_is_dense fun v h => state_total hi hc hv he hd fun n => ?_
  obtain ⟨z,hz⟩ := hs n
  refine ⟨z,core_subset hb hz,?_⟩
  filter_upwards [(core_open n δ).mem_nhds hz] with w hw
  exact h _ ⟨⟨n,w,hw⟩,rfl⟩

lemma target_dense {A : Motion} (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hb : Metric.ball pole δ ⊆ upper) (hu : uniform δ A)
    (hs : ∀ n, (overlap A⁻¹ n δ).Nonempty) :
    Dense (Submodule.span ℂ (range (target (δ := δ) V Δ A)) : Set (cyclic V)) := by
  refine total_is_dense fun v h => state_total hi hc hv he hd fun n => ?_
  obtain ⟨z,hz⟩ := hs n
  refine ⟨z,core_subset hb hz.1,?_⟩
  filter_upwards [(overlap_open _ _ _).mem_nhds hz] with w hw
  have hh := h _ (mem_range_self (f := target V Δ A) (⟨n,_,hw.2.2⟩ : Index δ))
  change ⟪v,transformed V Δ A (mapped (extend A⁻¹) w)⟫_ℂ = 0 at hh
  rw [transformed,inner_smul_right,← mapped_mul A hw.2.1,mul_inv_cancel,mapped_id] at hh
  exact (mul_eq_zero.mp hh).resolve_left (multiplier_ne _ (hu.image hδ hb hw.2.2).1)

end
end ConformalQFT.Spacetime.Projective
