import ConformalQFT.Affine
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Reflected Gaussian characters. All positivity assertions use the
closed positive real ray in ℂ. No nonsingularity of a covariance is needed. -/
open MeasureTheory Set Filter Topology Matrix Finset
open scoped ComplexConjugate ComplexOrder
namespace ConformalQFT
noncomputable section
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ}

def quadratic (M : Matrix ι ι ℂ) (a : ι → ℂ) :=
  ∑ i, ∑ j, conj (a i) * a j * M i j

lemma quadratic_dot (M : Matrix ι ι ℂ) (a : ι → ℂ) :
    quadratic M a = star a ⬝ᵥ (M *ᵥ a) := by
  simp only [quadratic,dotProduct,mulVec,Pi.star_apply,Complex.star_def,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma quadratic_nonneg (h : M.PosSemidef) (a : ι → ℂ) : 0 ≤ quadratic M a :=
  (quadratic_dot M a).symm ▸ h.dotProduct_mulVec_nonneg a

lemma quadratic_real (h : M.IsHermitian) (a : ι → ℂ) : (quadratic M a).im = 0 := by
  have he : conj (quadratic M a) = quadratic M a := by
    simp only [quadratic,map_sum,map_mul,starRingEnd_self_apply]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have ht : conj (M j i) = M i j := h.apply i j
    rw [ht,mul_comm (a j)]
  have := congrArg Complex.im he
  simp only [Complex.conj_im] at this
  linarith

lemma psd_of_re (h : M.IsHermitian) (hp : ∀ a, 0 ≤ (quadratic M a).re) : M.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨h,fun a => ?_⟩
  rw [← quadratic_dot]
  exact Complex.nonneg_iff.mpr ⟨hp a,(quadratic_real h a).symm⟩

lemma nonneg_limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℂ} {z : ℂ}
    (ht : Tendsto f l (𝓝 z)) (hp : ∀ᶠ i in l, 0 ≤ f i) : 0 ≤ z := by
  refine Complex.nonneg_iff.mpr ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
    (hp.mono fun _ h => (Complex.nonneg_iff.mp h).1),?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (Complex.continuous_im.continuousAt.tendsto.comp ht)
    (hp.mono fun _ h => (Complex.nonneg_iff.mp h).2)

lemma quadratic_limit {α : Type*} {l : Filter α} [l.NeBot] {m : α → Matrix ι ι ℂ}
    (a : ι → ℂ) (ht : ∀ i j, Tendsto (fun x => m x i j) l (𝓝 (M i j)))
    (hp : ∀ᶠ x in l, 0 ≤ quadratic (m x) a) : 0 ≤ quadratic M a :=
  nonneg_limit (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => (ht i j).const_mul _) hp

lemma hadamard_pow (h : M.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j => M i j ^ n).PosSemidef := by
  induction n with
  | zero =>
    have ht : (Matrix.of fun i j => M i j ^ 0) =
        vecMulVec (fun _ : ι => (1:ℂ)) (star (fun _ => (1:ℂ))) := by
      ext i j
      simp [vecMulVec]
    rw [ht]
    exact posSemidef_vecMulVec_self_star _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.hadamard h

theorem schur_exp (h : M.PosSemidef) (a : ι → ℂ) :
    0 ≤ quadratic (Matrix.of fun i j => Complex.exp (M i j)) a := by
  let p (k : ℕ) : Matrix ι ι ℂ := (k.factorial:ℝ)⁻¹ • Matrix.of (fun i j => M i j ^ k)
  let m (s : Finset ℕ) := ∑ k ∈ s, p k
  refine quadratic_limit (m := m) (l := atTop) a ?_ (Eventually.of_forall fun s => ?_)
  · intro i j
    simp only [m,p,Matrix.sum_apply,Matrix.smul_apply,of_apply,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_natCast,Complex.exp_eq_exp_ℂ]
    change HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ * M i j ^ k) _
    simpa only [div_eq_inv_mul] using (NormedSpace.expSeries_div_hasSum_exp (M i j))
  · apply quadratic_nonneg
    unfold m
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact .zero
    | @insert k s hk ih =>
      rw [sum_insert hk]
      exact ((hadamard_pow h k).smul (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)).add ih

def gaussMatrix (d : ι → ℝ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => Complex.exp (M i j - (d i:ℂ)/2 - (d j:ℂ)/2)

theorem normalized_exp (h : M.PosSemidef) (d : ι → ℝ) (a : ι → ℂ) :
    0 ≤ quadratic (gaussMatrix d M) a := by
  have he := schur_exp h (fun i => a i * (Real.exp (-d i/2) : ℂ))
  refine he.trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [gaussMatrix,of_apply,map_mul,Complex.conj_ofReal]
  simp only [Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  rw [show M i j - (d i:ℂ)/2 - (d j:ℂ)/2 =
    M i j + (-(d i:ℂ)/2) + (-(d j:ℂ)/2) by ring,Complex.exp_add,Complex.exp_add]
  ring

section MatrixIntegral
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → Ω}

def gram (μ : Measure Ω) (θ : Ω → Ω) (F : ι → Ω → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∫ x, conj (F i (θ x)) * F j x ∂μ

lemma gram_eval {F : ι → Ω → ℂ}
    (hint : ∀ i j, Integrable (fun x => conj (F i (θ x)) * F j x) μ)
    (a : ι → ℂ) :
    (∫ x, conj (∑ i, a i * F i (θ x)) * (∑ i, a i * F i x) ∂μ) =
      quadratic (gram μ θ F) a := by
  let g (i j : ι) (x : Ω) := conj (a i) * a j * (conj (F i (θ x)) * F j x)
  have hg (i j) : Integrable (g i j) μ := (hint i j).const_mul _
  have h (x : Ω) : conj (∑ i, a i * F i (θ x)) * (∑ i, a i * F i x) =
      ∑ i, ∑ j, g i j x := by
    rw [map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold g; rw [map_mul]; ring
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hg i j]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

def phase (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

lemma phase_diff (x y : ℝ) : conj (phase x) * phase y = phase (y-x) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem gaussian_sum [IsFiniteMeasure μ] (hθ : Measurable θ) (X : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (d : ι → ℝ) (h : M.PosSemidef)
    (hchar : ∀ i j, (∫ x, phase (X j x - X i (θ x)) ∂μ) =
      Complex.exp (M i j - (d i:ℂ)/2 - (d j:ℂ)/2)) (a : ι → ℂ) :
    0 ≤ ∫ x, conj (∑ i, a i * phase (X i (θ x))) * (∑ i, a i * phase (X i x)) ∂μ := by
  let F (i : ι) (x : Ω) := phase (X i x)
  have he : gram μ θ F = gaussMatrix d M := by
    ext i j
    simp only [gram,F,gaussMatrix,of_apply,phase_diff,hchar]
  have hi (i j) : Integrable (fun x => conj (F i (θ x)) * F j x) μ := by
    simp only [F,phase_diff]
    have hf : Measurable phase := by unfold phase; fun_prop
    exact (integrable_const (μ := μ) (1:ℝ)).mono'
      (hf.comp ((hm j).sub ((hm i).comp hθ))).aestronglyMeasurable
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  exact (normalized_exp h d a).trans_eq ((gram_eval hi a).trans (congrArg (quadratic · a) he)).symm

end MatrixIntegral
end
end ConformalQFT
