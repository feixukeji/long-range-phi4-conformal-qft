import ConformalQFT.WightmanPointTube

/-! Common complex translations of point products. The semigroup acts
on the first free gap and fixes the empty product. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
open Spectral
noncomputable section
set_option maxHeartbeats 1250000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {r : ℝ} {z : Points n} {a : TubePoint}

def offset (a : TubePoint) (z : Points n) : Points n := fun i => a+z i

lemma offset_add (a b : TubePoint) (z : Points n) :
    offset a (offset b z) = offset (a+b) z := by funext i; simp [offset,add_assoc]

@[simp] lemma offset_zero (z : Points n) : offset 0 z = z := by funext i; simp [offset]

lemma offset_analytic (a : TubePoint) (z : Points n) : AnalyticAt ℂ (offset a) z :=
  (analyticAt_const (v := fun _ : Fin n => a)).add analyticAt_id

lemma offset_diff (a : TubePoint) (z : Points n) (i j : Fin n) :
    offset a z j-offset a z i = z j-z i := by simp [offset]

lemma offset_buffer (hz : z ∈ buffer n r) (ha : a ∈ closedUpper) :
    offset a z ∈ buffer n r := by
  constructor
  · intro i
    rw [offset,add_comm,add_sub_right_comm]
    exact upper_add (hz.1 i) ha
  intro i j hij
  rw [offset_diff]; exact hz.2 i j hij

lemma offset_gaps (a : TubePoint) (r : ℝ) (z : Points (n+1)) :
    freeGaps r (offset a z) 0 = a+freeGaps r z 0 ∧
      Fin.tail (freeGaps r (offset a z)) = Fin.tail (freeGaps r z) := by
  constructor
  · simp [freeGaps,offset,add_sub_assoc]
  funext i
  simp [Fin.tail,freeGaps,offset_diff]

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V)
include hi hc hv

lemma evolve_vacuum (ha : a ∈ closedUpper) : evolve V a (V emptyWord) = V emptyWord := by
  have h₁ : AnalyticOnNhd ℂ (fun z : Points 1 => evolve V (z 0) (V emptyWord)) (buffer 1 0) := by
    intro z hz
    have h₀ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => TubePoint) 0).analyticAt z
    exact evolve_analytic hi hc hv h₀ analyticAt_const (by simpa using hz.1 0)
  have h₂ : ∀ u ∈ upper, evolve V u (V emptyWord) = V emptyWord := by
    intro u hu
    have h : (fun _ : Fin 1 => u) ∈ buffer 1 0 := by
      refine ⟨fun _ => by simpa,fun i j hij => False.elim ?_⟩
      exact hij.ne (Subsingleton.elim ..)
    have h' (x : Sites 1) (hx : x ∈ euclideanBuffer 1 0) :
        evolve V (rotate x 0) (V emptyWord) = V emptyWord := by
      change evolve V (wick (x 0)) _ = _
      rw [evolve_wick hi hc hv (hx.1 0).le,trans_apply hi hv (hx.1 0).le]
      exact vec_nil _
    have hh := buffer_identity h₁ (analyticOnNhd_const (v := V emptyWord)) h'
    exact @hh (fun _ => u) h
  have hm : wick e₀ ∈ upper := wick_upper.mpr (by simp)
  have hh := h₂ _ (upper_add hm ha)
  rw [add_comm,evolve_add hi hc hv ha (upper_sub hm)] at hh
  change evolve V a (evolve V (wick e₀) _) = _ at hh
  rwa [h₂ _ hm] at hh

lemma vacuum_evolve (ha : a ∈ closedUpper) (v : H) :
    ⟪V emptyWord,evolve V a v⟫_ℂ = ⟪V emptyWord,v⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    evolve_star hi hc hv ha,evolve_vacuum hi hc hv (reflect_closed ha)]

lemma truncated_offset (ha : a ∈ closedUpper) (hz : z ∈ buffer n r) (M : ℝ) (f : Tests n) :
    truncated V r M f (offset a z |> freeGaps r) =
      evolve V a (truncated V r M f (freeGaps r z)) := by
  rw [truncated,truncated,map_smul]
  cases n with
  | zero => rw [chain,chain,evolve_vacuum hi hc hv ha]
  | succ n =>
    rw [chain,chain,(offset_gaps ..).1,(offset_gaps ..).2,
      evolve_add hi hc hv ha (upper_sub (freeGaps_mem hz 0))]
    rfl

variable (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include he hd

lemma packet_shift (ha : a ∈ closedUpper) (hz : z ∈ buffer n 0) :
    packet V (offset a z) = evolve V a (packet V z) := by
  have h := ((evolve V a).continuous.tendsto _).comp (packet_limit hi hc he hv hd hz)
  refine tendsto_nhds_unique_of_eventuallyEq
    (packet_limit hi hc he hv hd (offset_buffer hz ha)) h ?_
  filter_upwards [(step_tendsto.mono_right nhdsWithin_le_nhds).eventually (buffer_eventually hz)]
    with k hk
  have h₁ {w : Points n} (hw : w ∈ gaps n) :=
    truncation_limit hi hc he hv one_pos (exp_exists ν 1 (delta n k)).choose_spec.1
      (exp_exists ν 1 (delta n k)).choose_spec.2 (step_pos k) (delta_local n k) hw
  exact tendsto_nhds_unique_of_eventuallyEq (h₁ (freeGaps_mem (offset_buffer hk ha)))
    (((evolve V a).continuous.tendsto _).comp (h₁ (freeGaps_mem hk)))
    (Eventually.of_forall fun _ => truncated_offset hi hc hv ha hk _ _)

end
end ConformalQFT.Spacetime.Wick
