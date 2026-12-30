import ConformalQFT.WightmanHeight

/-! The analytic point products give tempered boundary values for every
Schwartz kernel. We keep the continuous linear maps on the full word
Hilbert space until we have identified the cyclic subspace. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1350000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {w : ℂ}

def raised (V : Word → H) (w : ℂ) (x : Sites n) := packet V (plane w x)

def boundary (V : Word → H) (f : Kernel n) :=
  limUnder (𝓝[>] 0) (rayIntegral (raised V) f)

def products (V : Word → H) : List Test → H :=
  List.ofFnRec (C := fun _ => H) (fun _ f => boundary V (tensor f))

lemma products_ofFn (V : Word → H) (f : Tests n) :
    products V (List.ofFn f) = boundary V (tensor f) := List.ofFnRec_ofFn ..

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hd : Δ ≤ 1)
include hi hc hv he hd

lemma raised_cont (n : ℕ) (hw : 0 < w.im) : Continuous (raised (n := n) V w) :=
  continuous_iff_continuousAt.mpr fun x =>
    (packet_analytic hi hc he hv hd _ _ (plane_mem x hw)).continuousAt.comp
      (plane_continuous w).continuousAt

lemma raised_bound (hw : 0 < w.im) (x : Sites n) :
    ‖raised V w x‖ ≤ (pointConst ν n * scaleR n w ^ degree n * 2^(degree n-1)) *
      weight (degree n) x := by
  have h₁ := scaleR_gt n hw
  have h₂ := pointConst_pos ν n
  have h₃ := zero_lt_one.trans h₁
  have h₀ : 1 ≤ scaleR n w * (1+‖x‖) :=
    one_le_mul_of_one_le_of_one_le h₁.le (le_add_of_nonneg_right (norm_nonneg _))
  refine (packet_bound hi hc he hv hd h₀ (plane_window hw x)).trans ?_
  rw [mul_pow,← mul_assoc,mul_assoc _ (2^(degree n-1)),weight]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [one_pow] using add_pow_le zero_le_one (norm_nonneg x) (degree n)) (by positivity)

lemma raised_box (hw : w ∈ stripBox) (x : Sites n) :
    w.im ^ degree n * ‖raised V w x‖ ≤
      (pointConst ν n * (20+8*n)^degree n * 2^(degree n-1)) * weight (degree n) x := by
  have h₁ := scaleR_gt n hw.1
  have h₂ := pointConst_pos ν n
  have h₃ := weight_pos (degree n) x
  have h₄ := hw.1
  have h₅ := zero_lt_one.trans h₁
  refine (mul_le_mul_of_nonneg_left (raised_bound hi hc hv he hd hw.1 x) (by positivity)).trans ?_
  have h := pow_le_pow_left₀ (by positivity) (box_scale n hw) (degree n)
  rw [mul_pow] at h
  linarith only [mul_le_mul_of_nonneg_left h (show
    0 ≤ pointConst ν n * 2^(degree n-1) * weight (degree n) x by positivity)]

lemma raised_integrable (f : Kernel n) (hw : 0 < w.im) :
    Integrable (fun x => f x • raised V w x) :=
  poly_integrable _ (raised_cont hi hc hv he hd _ hw).aestronglyMeasurable
    (raised_bound hi hc hv he hd hw)

lemma boundary_exists (n : ℕ) :
    ∃ L : Kernel n →L[ℂ] H, ∀ f, Tendsto (rayIntegral (raised V) f) (𝓝[>] 0) (𝓝 (L f)) := by
  refine ray_limit (v := clock n) (fun x w hw => ?_) (fun _ hw => raised_cont hi hc hv he hd _ hw)
    (fun w _ s x => ?_) (fun _ hw x => raised_box hi hc hv he hd hw x)
  · exact ((packet_analytic hi hc he hv hd _ _ (plane_mem x hw)).comp (f := fun u => plane u x)
      (plane_analytic x w)).differentiableAt
  simp only [raised,plane_shift]

lemma boundary_limit (f : Kernel n) :
    Tendsto (rayIntegral (raised V) f) (𝓝[>] 0) (𝓝 (boundary V f)) := by
  obtain ⟨L,hL⟩ := boundary_exists hi hc hv he hd n
  unfold boundary
  rw [(hL f).limUnder_eq]
  exact hL f

lemma product_limit (f : Tests n) :
    Tendsto (rayIntegral (raised V) (tensor f)) (𝓝[>] 0) (𝓝 (products V (List.ofFn f))) := by
  rw [products_ofFn]
  exact boundary_limit hi hc hv he hd _

lemma products_tempered (n : ℕ) :
    ∃ W : Kernel n →L[ℂ] H, ∀ f : Fin n → Test, ∃ k : Kernel n,
      (∀ x, k x = ∏ i, (f i (x i) : ℂ)) ∧ W k = products V (List.ofFn f) := by
  obtain ⟨L,hL⟩ := boundary_exists hi hc hv he hd n
  exact ⟨L,fun f => ⟨tensor f,tensor_apply f,tendsto_nhds_unique (hL _)
    (product_limit hi hc hv he hd f)⟩⟩

lemma products_nil : products V [] = V emptyWord := by
  have h := product_limit hi hc hv he hd (n := 0) Fin.elim0
  rw [List.ofFn_zero] at h
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun r => ?_)
  unfold rayIntegral
  rw [Measure.volume_pi_eq_dirac (0 : Sites 0),integral_dirac,raised,packet_empty hi hc he hv,tensor_apply]
  simp

lemma vacuum_slice (f : Tests n) {r : ℝ} (hr : 0 < r) (x : Sites n) :
    (∏ i, (f i (x i) : ℂ)) * scalar V (fun i => above (x i) ((i.val:ℝ)*r)) =
      ⟪V emptyWord,tensor f x • raised V (height r) x⟫_ℂ := by
  have h := plane_mem x (w := height r) (by simpa)
  rw [plane_start] at h
  rw [scalar_eq hi hc hv he hd h,inner_smul_right,tensor_apply,raised,plane_start]

lemma wick_rotation (h1 : E1 S) : WickRotation S (products V) := by
  intro n
  refine ⟨scalar V,scalar_analytic hi hc hv he hd n,
    fun _ hx => scalar_wick hi hc hv he hd h1 hx,fun f => ?_⟩
  dsimp only
  have hI (r : ℝ) (hr : 0 < r) := raised_integrable hi hc hv he hd (tensor f)
    (w := height r) (by simpa)
  constructor
  · intro r hr
    simp_rw [vacuum_slice hi hc hv he hd f hr]
    exact (hI r hr).const_inner _
  rw [products_nil hi hc hv he hd]
  refine ((tendsto_const_nhds (x := V emptyWord)).inner (𝕜 := ℂ)
    (product_limit hi hc hv he hd f)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [rayIntegral,vacuum_slice hi hc hv he hd f (show 0 < r from hr)]
  exact (integral_inner (hI r hr) _).symm

end
end ConformalQFT.Spacetime.Wick
