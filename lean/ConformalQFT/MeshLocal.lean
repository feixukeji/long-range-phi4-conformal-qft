import ConformalQFT.MeshStationary
import ConformalQFT.SpinLaplace
import ConformalQFT.SpinScales

/-! Infinite-volume identification from the fixed-scale and joint
Laplace limits. Only the fixed-scale limit at bare spacing is needed
to recover every cylinder, in both implementations of the box. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 SpinCompact SpinStates SpinScales
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1400000

variable {N : ℕ → ℕ} {s g m Δ : ℝ} {π : State} {ν : Law}

theorem stationary_limit (hN : ∀ n, Odd (N n)) (ht : Tendsto N atTop atTop) (hg : 0 < g)
    (hl : ∀ (E : Finset Site) (a : E → ℝ), ∃ r : ℝ, Tendsto
      (fun n => ∫ σ, Real.exp (linear a σ) ∂signedLaw s g m (hN n)) atTop (𝓝 r)) :
    ∃ π : State, StateLimit (fun n => signedLaw s g m (hN n)) atTop π ∧
      StateLimit (fun n => paddedLaw s g m (N n)) atTop π ∧
      (∀ z, MeasurePreserving (SpinTemper.shift z) π π) ∧ MeasurePreserving Neg.neg π π ∧
      (∀ b, ∃ C > (0:ℝ), ExpBound π b C) ∧
      (∀ (E : Finset Site) (a : E → ℝ), Integrable (fun σ => Real.exp (linear a σ)) π ∧
        Tendsto (fun n => ∫ σ, Real.exp (linear a σ) ∂signedLaw s g m (hN n)) atTop
          (𝓝 (∫ σ, Real.exp (linear a σ) ∂π))) ∧
      ∀ n : ℕ, ∀ x : Fin n → Site, Integrable (fun σ => ∏ j, σ (x j)) π ∧
        Tendsto (fun i => ∫ σ, ∏ j, σ (x j) ∂signedLaw s g m (hN i)) atTop
          (𝓝 (∫ σ, ∏ j, σ (x j) ∂π)) := by
  have hb := signed_bound hN hg hl
  obtain ⟨P,hw,he,hl',hm⟩ := state_of_laplace _
    (Eventually.of_forall fun n => signed_probability (hN n) s hg m) hb hl
  exact ⟨P,hw,padded_limit hN ht hg hw hb,
    fun z => invariant_limit hw (shift_continuous z) fun n => signed_stationary (hN n) _ _ _ _,
    invariant_limit hw continuous_neg fun n => signed_reversal (hN n) _ _ _,he,hl',hm⟩

lemma sample_linear (Δ : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {f : Test} (hf : HasCompactSupport f) :
    ∃ E : Finset Site, ∃ a : E → ℝ, sampled Δ Λ f = linear a := by
  obtain ⟨n,hn⟩ := sample_finite hΛ hf
  refine ⟨ball n,fun z => Λ^(Δ-3) * f (Λ⁻¹ • embed z.val),?_⟩
  funext σ
  rw [sampled,tsum_eq_sum (s := ball n) (fun z hz => by
    rw [not_imp_comm.mp (hn z) hz,mul_zero]),linear]
  rw [← Finset.sum_coe_sort (ball n)]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

lemma successive_limit {f : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ n, Tendsto (f n) atTop (𝓝 (u n)))
    (h' : Tendsto (Function.uncurry f) (atTop ×ˢ atTop) (𝓝 c)) :
    Tendsto u atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨A,ha,B,hb,he⟩ := Filter.mem_prod_iff.mp (Metric.tendsto_nhds.mp h' _ (half_pos hd))
  filter_upwards [ha] with n hn
  refine lt_of_le_of_lt (le_of_tendsto ((h n).dist tendsto_const_nhds) ?_) (half_lt_self hd)
  filter_upwards [hb] with j hj
  exact (show dist (f n j) c < δ/2 from he (show (n,j) ∈ A ×ˢ B from ⟨hn,hj⟩)).le

/-- Pass the joint bound to the thermodynamic limit at each fixed
observation scale. The second box parameter can depend on the test. -/
theorem infinite_laplace {L : ℝ} (hL : 1 < L) (hi : IsScaleInvariantField Δ ν)
    {μ : ℕ → State}
    (hf : ∀ (E : Finset Site) (a : E → ℝ), Integrable (fun σ => Real.exp (linear a σ)) π ∧
      Tendsto (fun n => ∫ σ, Real.exp (linear a σ) ∂μ n) atTop
        (𝓝 (∫ σ, Real.exp (linear a σ) ∂π)))
    (hj : ∀ K : Set Test, IsCompact K → (∃ D : Set R3, IsCompact D ∧ ∀ f ∈ K, tsupport f ⊆ D) →
      ∀ δ > (0:ℝ), ∀ᶠ nm : ℕ × ℕ in atTop ×ˢ atTop, ∀ f ∈ K,
        |(∫ σ, Real.exp (sampled Δ (L^nm.1) f σ) ∂μ (nm.1+nm.2)) -
          ∫ φ, Real.exp (φ f) ∂ν| < δ) :
    ∀ f : Test, HasCompactSupport f → ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (1:ℝ) L,
      Integrable (fun σ => Real.exp (sampled Δ (L^n*r) f σ)) π ∧
      |(∫ σ, Real.exp (sampled Δ (L^n*r) f σ) ∂π) - ∫ φ, Real.exp (φ f) ∂ν| < δ := by
  intro f hc δ hd
  obtain ⟨D,hD,hs⟩ := common_support Δ L hc
  let K := range (family Δ L f)
  have hK (w) (hw : w ∈ K) : tsupport w ⊆ D := by
    obtain ⟨r,rfl⟩ := hw
    exact hs r r.property _
  obtain ⟨A,hA,B,hB,he⟩ := Filter.mem_prod_iff.mp
    (hj K (family_compact Δ L hc) ⟨D,hD,hK⟩ _ (half_pos hd))
  filter_upwards [hA] with n hn
  intro r hr
  have hr' := zero_lt_one.trans_le hr.1
  have hp := pow_pos (zero_lt_one.trans hL) n
  apply (mesh_interval (π := π) hi hp hr' f δ).mp
  let w := dilate Δ hr' f
  have hw : w ∈ K := ⟨⟨r,hr⟩,rfl⟩
  have hw' : HasCompactSupport w := hD.of_isClosed_subset (isClosed_tsupport _) (hK _ hw)
  obtain ⟨E,a,ha⟩ := sample_linear Δ hp hw'
  obtain ⟨ha₁,ha₂⟩ := hf E a
  rw [← ha] at ha₁ ha₂
  have ht : Tendsto (fun j => n+j) atTop atTop := tendsto_atTop_mono
    (fun j => Nat.le_add_left j n) tendsto_id
  refine ⟨ha₁,lt_of_le_of_lt (le_of_tendsto
    (((ha₂.comp ht).sub_const (∫ φ, Real.exp (φ w) ∂ν)).abs) ?_)
    (half_lt_self hd)⟩
  filter_upwards [hB] with j hj'
  exact (he (show (n,j) ∈ A ×ˢ B from ⟨hn,hj'⟩) w hw).le

end
end ConformalQFT.Lattice.Mesh
