import ConformalQFT.WightmanExchange

/-! The difference of the two scalar matrix elements tends to zero
locally at a spacelike pair. Compactness makes the estimate uniform
on the support of any one compact product test. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1300000
attribute [local instance] sites_haar
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n m : ℕ} {s : ℝ} {a : Points m} {x : Sites (n+2)}

def difference (V : Word → H) (a : Points m) (s t : ℝ) (x : Sites (n+2)) :=
  ⟪packet V a,packet V (stagger s t x)⟫_ℂ -
    ⟪packet V a,packet V (stagger s t (x ∘ exchange n))⟫_ℂ

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1)
include hi hc hv he hd

lemma local_difference (ha : a ∈ buffer m 0) (hs : 0 < s)
    (hx : 0 < interval (x 1-x 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℝ × Sites (n+2) in 𝓝 (0,x), 0 < q.1 → ‖difference V a s q.1 q.2‖ < ε := by
  let b (q : ℝ × Sites (n+2)) := joined a (stagger s q.1 q.2)
  let c (q : ℝ × Sites (n+2)) := joined a (stagger s q.1 (q.2 ∘ exchange n))
  have hJ : Continuous (joined a (m := n+2)) := continuous_iff_continuousAt.mpr fun y =>
    (joined_analytic_right a y).continuousAt
  have hb : Continuous b := hJ.comp (stagger_cont s)
  have hc' : Continuous c := hb.comp (continuous_fst.prodMk ((exchange_cont n).comp continuous_snd))
  have h' : 0 < interval ((x ∘ exchange n) 1 - (x ∘ exchange n) 0) := by
    simpa only [Function.comp_apply,exchange_one,exchange_zero] using spacelike_symm hx
  obtain ⟨R,hR⟩ := stagger_turn ha hs hx
  obtain ⟨Q,hQ⟩ := stagger_turn ha hs h'
  let u := ((0:ℝ),x)
  have h₁ : changeAll R (b u) ∈ tube _ := hR
  have h₂ : changeAll Q (c u) ∈ tube _ := hQ
  have h₃ : b u ∘ rightPerm m n = c u := joined_exchange a s x
  have h₄ : scalar V (changeAll R (b u)) = scalar V (changeAll Q (c u)) := by
    rw [← h₃] at h₂ ⊢
    exact rotated_equal hi hc hv he hd _ _ _ h₁ h₂
  have h₅ := (changeAll_cont R).comp hb
  have h₆ := (changeAll_cont Q).comp hc'
  have hlim := (((scalar_analytic hi hc hv he hd _ _ h₁).continuousAt.tendsto.comp
    (h₅.tendsto u)).sub ((scalar_analytic hi hc hv he hd _ _ h₂).continuousAt.tendsto.comp
      (h₆.tendsto u))).norm
  rw [h₄,sub_self,norm_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε),
    (h₅.tendsto u).eventually ((tube_open _).mem_nhds h₁),
    (h₆.tendsto u).eventually ((tube_open _).mem_nhds h₂)] with q hq hq₁ hq₂ ht
  have hm (y : Sites (n+2)) := stagger_mem hs.le ht y
  have p (y : Sites (n+2)) := packet_pair hi hc hv he hd (euclidean hi hc) (symmetric hc) ha (hm y)
  rw [difference,p,p,rotated_invariant hi hc hv he hd R
    (joined_mem ha (hm _)) hq₁,rotated_invariant hi hc hv he hd Q (joined_mem ha (hm _)) hq₂]
  exact hq

lemma uniform_difference (ha : a ∈ buffer m 0) (hs : 0 < s)
    {f : Tests (n+2)} (hf : HasCompactSupport (tensor f)) (hsep : separated (f 0) (f 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ tsupport (tensor f), ‖difference V a s t x‖ < ε := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ tsupport (tensor f), 0 < t → ‖difference V a s t x‖ < ε := by
    apply hf.isCompact.eventually_forall_of_forall_eventually
    intro x hx
    have h' := Projective.tensor_support f hx
    exact local_difference hi hc hv he hd ha hs
      (spacelike_symm (hsep _ (h' 0) _ (h' 1))) hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin] with t ht h₀ x hx
  exact ht x hx h₀

lemma difference_limit (ha : a ∈ buffer m 0) (hs : 0 < s)
    {f : Tests (n+2)} (hf : HasCompactSupport (tensor f)) (hsep : separated (f 0) (f 1)) :
    Tendsto (fun t => ∫ x, tensor f x * difference V a s t x) (𝓝[>] 0) (𝓝 0) := by
  let M := ∫ x, ‖tensor f x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hI := (tensor f).integrable (μ := volume)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ : 0 < ε/(M+1) := by positivity
  filter_upwards [uniform_difference hi hc hv he hd ha hs hf hsep h₀] with t ht
  rw [dist_zero_right]
  refine (norm_integral_le_of_norm_le (hI.norm.mul_const (ε/(M+1))) ?_).trans_lt ?_
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ tsupport (tensor f)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht x hx).le (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [integral_mul_const,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  change M*ε < _
  linarith

end
end ConformalQFT.Spacetime.Wick
