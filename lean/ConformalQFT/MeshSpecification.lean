import ConformalQFT.MeshNormal
import ConformalQFT.SpinSpecification

/-! Finite conditional laws with a varying interaction matrix and boundary
field. The quartic term gives local domination for arbitrary real matrices. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Griffiths
open scoped BoundedContinuousFunction

variable {E : Finset Site}

noncomputable def logDensity (s g m : ℝ) (A : Matrix E E ℝ) (b x : Space E) :=
  -quadratic A x + ∑ i, (x i * b i - potential s g m (x i))

noncomputable def localLaw (s g m : ℝ) (A : Matrix E E ℝ) (b : Space E) :=
  (MeasureTheory.volume : Measure (Space E)).tilted (logDensity s g m A b)

noncomputable def update (s g m : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ)
    (p : Matrix E E ℝ × Spin × Space E) :=
  ∫ t, f (replace E p.2.1 t) ∂localLaw s g m p.1 p.2.2

private noncomputable def matrixCost (A : Matrix E E ℝ) := ∑ i, ∑ j, |A i j|

private lemma matrixCost_continuous : Continuous (matrixCost (E := E)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).abs

private lemma continuous_logDensity (s g m : ℝ) {X : Type} [TopologicalSpace X]
    {A : X → Matrix E E ℝ} {b x : X → Space E}
    (hA : Continuous A) (hb : Continuous b) (hx : Continuous x) :
    Continuous (fun y => logDensity s g m (A y) (b y) (x y)) := by
  unfold logDensity quadratic
  refine Continuous.add (Continuous.neg (Continuous.div_const ?_ _)) ?_
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((continuous_apply i).comp hx).mul (hA.matrix_elem i j)).mul ((continuous_apply j).comp hx)
  · unfold potential wick2 wick4
    fun_prop

private lemma quadratic_cost {A : Matrix E E ℝ} {R : ℝ} (hA : matrixCost A ≤ R)
    (x : Space E) : -quadratic A x ≤ R * ∑ i, (x i)^2 := by
  have hs : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi (i : E) : (x i)^2 ≤ ∑ j, (x j)^2 :=
    Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h : -(∑ i, ∑ j, x i * A i j * x j) ≤ matrixCost A * ∑ i, (x i)^2 := by
    rw [matrixCost, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, mul_comm |x i|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j),
        hi i, hi j]) (abs_nonneg _)
  have hn : 0 ≤ matrixCost A := by unfold matrixCost; positivity
  unfold quadratic
  linarith only [h, mul_nonneg hn hs, mul_le_mul_of_nonneg_right hA hs]

/-- Reserve `R` units of quadratic decay for the interaction and one unit
for the integrable Gaussian bound. -/
private lemma onsite_upper (s : ℝ) {g : ℝ} (hg : 0 < g) (m R : ℝ) :
    ∃ D : ℝ, ∀ t b : ℝ, |b| ≤ R →
      t*b - potential s g m t + (R+1)*t^2 ≤ D := by
  let q := R + 2 + 6*g*variance s - m
  refine ⟨R^2 + B s g m + q^2/(4*g), fun t b hb => ?_⟩
  have hq : q*t^2 - g*t^4 ≤ q^2/(4*g) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2*g*t^2 - q)]
  have hlin : t*b ≤ t^2 + R^2 := by
    have he := sq_le_sq.mpr (hb.trans (le_abs_self _))
    nlinarith only [he, sq_nonneg (t-b), sq_nonneg t, sq_nonneg b]
  unfold q at hq ⊢
  unfold potential wick2 wick4 B
  linarith only [hq, hlin]

private lemma density_majorant (s : ℝ) {g : ℝ} (hg : 0 < g) (m R : ℝ) (E : Finset Site) :
    ∃ w : Space E → ℝ, Integrable w ∧ ∀ (A : Matrix E E ℝ) (b : Space E),
      max (matrixCost A) ‖b‖ ≤ R → ∀ x, Real.exp (logDensity s g m A b x) ≤ w x := by
  obtain ⟨D,hD⟩ := onsite_upper s hg m R
  have hi : Integrable (fun x : Space E => ∏ i, Real.exp (-1 * (x i)^2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-1 * t^2))
      fun _ => integrable_exp_neg_mul_sq one_pos
  refine ⟨_, hi.const_mul (Real.exp (∑ _ : E, D)), fun A b h x => ?_⟩
  obtain ⟨hA,hb⟩ := max_le_iff.mp h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hD (x i) (b i) ((norm_le_pi_norm b i).trans hb)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, Real.exp_le_exp, logDensity]
  linarith only [hsum, quadratic_cost hA x]

theorem density_integrable (s : ℝ) {g : ℝ} (hg : 0 < g) (m : ℝ) (A : Matrix E E ℝ) (b : Space E) :
    Integrable (fun x => Real.exp (logDensity s g m A b x)) := by
  obtain ⟨w,hi,hw⟩ := density_majorant s hg m (max (matrixCost A) ‖b‖) E
  have hc : Continuous (logDensity s g m A b) :=
    continuous_logDensity s g m continuous_const continuous_const continuous_id
  refine hi.mono' hc.rexp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hw A b le_rfl x

theorem local_probability (s : ℝ) {g : ℝ} (hg : 0 < g) (m : ℝ) (A : Matrix E E ℝ) (b : Space E) :
    IsProbabilityMeasure (localLaw s g m A b) :=
  isProbabilityMeasure_tilted (density_integrable s hg m A b)

private lemma update_ratio (s g m : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ)
    (p : Matrix E E ℝ × Spin × Space E) :
    update s g m E f p =
      (∫ t, Real.exp (logDensity s g m p.1 p.2.2 t) * f (replace E p.2.1 t)) /
        (∫ t, Real.exp (logDensity s g m p.1 p.2.2 t)) := by
  rw [update, localLaw, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]

private lemma continuous_numerator (s : ℝ) {g : ℝ} (hg : 0 < g) (m : ℝ) (E : Finset Site)
    (f : Spin →ᵇ ℝ) :
    Continuous (fun p : Matrix E E ℝ × Spin × Space E =>
      ∫ t, Real.exp (logDensity s g m p.1 p.2.2 t) * f (replace E p.2.1 t)) := by
  have hc : Continuous (fun q : (Matrix E E ℝ × Spin × Space E) × Space E =>
      Real.exp (logDensity s g m q.1.1 q.1.2.2 q.2) * f (replace E q.1.2.1 q.2)) :=
    (continuous_logDensity s g m continuous_fst.fst continuous_fst.snd.snd continuous_snd).rexp.mul
      (f.continuous.comp ((Spec.replace_continuous E).comp
        (continuous_fst.snd.fst.prodMk continuous_snd)))
  let size (p : Matrix E E ℝ × Spin × Space E) := max (matrixCost p.1) ‖p.2.2‖
  have hsize : Continuous size :=
    (matrixCost_continuous.comp continuous_fst).max continuous_snd.snd.norm
  let : FirstCountableTopology (Matrix E E ℝ) :=
    inferInstanceAs (FirstCountableTopology (E → E → ℝ))
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨w,hi,hw⟩ := density_majorant s hg m (size p + 1) E
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun q =>
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (hi.mul_const ‖f‖) (ae_of_all _ fun t =>
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [(hsize.tendsto p).eventually_le_const (lt_add_one (size p))] with q hq
  refine ae_of_all _ fun t => ?_
  have he := hw q.1 q.2.2 hq t
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul he (f.norm_coe_le_norm _) (norm_nonneg _) ((Real.exp_pos _).le.trans he)

theorem continuous_update (s : ℝ) {g : ℝ} (hg : 0 < g) (m : ℝ) (E : Finset Site)
    (f : Spin →ᵇ ℝ) : Continuous (update s g m E f) := by
  rw [funext (update_ratio s g m E f)]
  have hz := continuous_numerator s hg m E 1
  simp only [show ∀ σ : Spin, (1 : Spin →ᵇ ℝ) σ = 1 from fun _ => rfl, mul_one] at hz
  exact (continuous_numerator s hg m E f).div hz fun p =>
    (integral_exp_pos (density_integrable s hg m p.1 p.2.2)).ne'

theorem update_bound (s : ℝ) {g : ℝ} (hg : 0 < g) (m : ℝ) (E : Finset Site) (f : Spin →ᵇ ℝ)
    (p : Matrix E E ℝ × Spin × Space E) : ‖update s g m E f p‖ ≤ ‖f‖ := by
  have := local_probability s hg m p.1 p.2.2
  unfold update
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖)
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)).trans ?_
  simp

end ConformalQFT.Lattice.Mesh
