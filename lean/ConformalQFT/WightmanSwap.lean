import ConformalQFT.WightmanSlice

/-! Interchanging the Euclidean smoothing kernel with the test at a
slab insertion, first by Fubini and then by uniqueness on the tube. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
namespace ConformalQFT.Spacetime.Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments} {Δ : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}
    {n : ℕ} {r s L K : ℝ} {f g : Tests n} {x : Sites n} {z : Points n}

def average (f : Tests n) (A : Points n → H) (z : Points n) :=
  ∫ a, testProduct f a • A (rotate a+z)

lemma shifted_euclidean (hx : x ∈ euclideanBuffer n (r+s)) {a : Sites n}
    (ha : ∀ i, ‖a i‖ ≤ r) : a+x ∈ euclideanBuffer n s := by
  apply wick_buffer.mp
  change rotate (a+x) ∈ _
  rw [rotate_add]
  exact rotated_buffer (wick_buffer.mpr hx) ha

lemma average_analytic (hr : 0 ≤ r) (hf : Localized r f) {A : Points n → H}
    (hA : AnalyticOnNhd ℂ A (buffer n s)) :
    AnalyticOnNhd ℂ (average f A) (buffer n (r+s)) :=
  fun _ hz => analytic_integral (buffer_open _ _) hA rotate_continuous
    (prod_continuous f) (prod_compact hr hf) (fun _ ha => rotated_buffer hz (prod_near hr hf ha))

omit [CompleteSpace H] in
lemma average_bound (hr : 0 ≤ r) (hf : Localized r f)
    (hp : ∀ a, 0 ≤ testProduct f a) (hm : ∫ a, testProduct f a = 1)
    {A : Points n → H} {B : ℝ} (hb : ∀ a, (∀ i, ‖a i‖ ≤ r) → ‖A (rotate a+z)‖ ≤ B) :
    ‖average f A z‖ ≤ B := by
  refine (norm_integral_le_of_norm_le ((prod_int f).mul_const B) ?_).trans_eq
    (by rw [integral_mul_const,hm,one_mul])
  refine ae_of_all _ fun a => ?_
  by_cases ha : a ∈ tsupport (testProduct f)
  · rw [norm_smul,Real.norm_of_nonneg (hp a)]
    exact mul_le_mul_of_nonneg_left (hb a (prod_near hr hf ha)) (hp a)
  simp [image_eq_zero_of_notMem_tsupport ha]

variable (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) (hv : RealizesWords ν V)
include hi hc he hv

lemma average_real (hr : 0 < r) (hf : Localized r f)
    (hs : 0 < s) (hk : 0 < K) (hg : Localized s g) (hx : x ∈ euclideanBuffer n (r+s)) :
    average f (insertions V s K g) (rotate x) =
      ∫ a, ∫ b, testProduct f a • testProduct g b • point V (b+(a+x)) := by
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  by_cases ha : a ∈ tsupport (testProduct f)
  · rw [← rotate_add,rotate,point_integral hi hc he hv hs hk hg
      (shifted_euclidean hx (prod_near hr.le hf ha)),integral_smul]
  simp [image_eq_zero_of_notMem_tsupport ha]

lemma average_swap (hr : 0 < r) (hl : 0 < L) (hf : Localized r f)
    (hs : 0 < s) (hk : 0 < K) (hg : Localized s g) (hz : z ∈ buffer n (r+s)) :
    average f (insertions V s K g) z = average g (insertions V r L f) z := by
  have h := average_analytic hs.le hg (insertions_analytic hi hc he hv hr hl hf)
  rw [add_comm s r] at h
  refine buffer_identity (average_analytic hr.le hf (insertions_analytic hi hc he hv hs hk hg))
    h (fun y hy => ?_) hz
  rw [average_real hi hc he hv hr hf hs hk hg hy,
    average_real hi hc he hv hs hg hr hl hf (by rwa [add_comm])]
  have hint : Integrable (fun p : Sites n × Sites n =>
      coupled f g p • point V (p.2+(p.1+y))) (volume.prod volume) := by
    refine integrable_weighted (((prod_continuous f).comp continuous_fst).mul
      ((prod_continuous g).comp continuous_snd)) ?_ ?_
    · exact (IsCompact.prod (prod_compact hr.le hf) (prod_compact hs.le hg)).of_isClosed_subset
        (isClosed_tsupport _) (coupled_support f g)
    intro p hp
    have h' := coupled_support f g hp
    have hm := shifted_mem (shifted_euclidean hy (prod_near hr.le hf h'.1)) (prod_near hs.le hg h'.2)
    exact (point_cont hi hc he hv hm).comp (f := fun p : Sites n × Sites n => p.2+(p.1+y))
      (by fun_prop)
  have heq := (integral_prod _ hint).symm.trans (integral_prod_symm _ hint)
  simp only [coupled,mul_smul] at heq
  refine heq.trans (integral_congr_ae (ae_of_all _ fun a =>
    integral_congr_ae (ae_of_all _ fun b => ?_)))
  dsimp only
  rw [add_left_comm a b,smul_comm (testProduct f b) (testProduct g a)]

end
end ConformalQFT.Spacetime.Wick
