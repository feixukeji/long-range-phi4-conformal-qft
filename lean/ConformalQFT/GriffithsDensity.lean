import ConformalQFT.Kinetic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The finite-volume free-boundary density and its polynomial moments. -/

namespace ConformalQFT.Lattice.Griffiths

open ConformalPhi4 MeasureTheory

noncomputable section

abbrev Space (E : Finset Site) := E → ℝ

def J (s : ℝ) {E : Finset Site} (i j : E) := coupling s (i.val - j.val) / 2
def A (s g m : ℝ) := kinetic s 0 / 2 + m - 6 * g * variance s
def B (s g m : ℝ) := m * variance s - 3 * g * (variance s)^2
def single (s g m h r : ℝ) := h*r + B s g m - A s g m * r^2 - g * r^4

def logW (s g m h : ℝ) {E : Finset Site} (t : Space E) :=
  ∑ i : E, ((∑ j : E, J s i j * t i * t j) + single s g m h (t i))

def W (s g m h : ℝ) {E : Finset Site} (t : Space E) := Real.exp (logW s g m h t)

def obs (E : Finset Site) {n : ℕ} (x : Fin n → Site) (t : Space E) :=
  ∏ i, replace E 0 t (x i)

variable {s g m h : ℝ} {E : Finset Site} {n : ℕ}

lemma J_nonneg (hs : s ∈ Set.Ioo (0:ℝ) 1) (i j : E) : 0 ≤ J s i j := by
  refine div_nonneg ?_ (by norm_num)
  by_cases he : i.val - j.val = 0
  · simp [he, coupling]
  · exact ((ferromagnetic hs).1 _ he).le

private lemma diagonal (s : ℝ) (t : Space E) (i : E) :
    (∑ j : E, t i * kinetic s (i.val - j.val) * t j) =
      kinetic s 0 * (t i)^2 - 2 * ∑ j : E, J s i j * t i * t j := by
  have he (j : E) : t i * kinetic s (i.val - j.val) * t j =
      (if i = j then kinetic s 0 * (t i)^2 else 0) - 2 * (J s i j * t i * t j) := by
    by_cases hij : i = j
    · subst j
      simp [J, coupling]
      ring
    · have hn : i.val - j.val ≠ 0 := sub_ne_zero.mpr (fun h => hij (Subtype.ext h))
      simp only [J, coupling, if_neg hn, if_neg hij]
      ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma logW_eq (s g m h : ℝ) (t : Space E) : -energy s g m h E 0 t = logW s g m h t := by
  rw [energy, neg_add, Finset.sum_div, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal]
  simp only [outside, Pi.zero_apply, mul_zero, ite_self, tsum_zero, add_zero]
  unfold single A B potential wick2 wick4
  ring

lemma replace_measurable (E : Finset Site) : Measurable (replace E 0) := by
  refine measurable_pi_lambda _ fun y => ?_
  by_cases hy : y ∈ E
  · simp only [replace, dif_pos hy]
    exact measurable_pi_apply _
  · simp only [replace, dif_neg hy]
    exact measurable_const

lemma obs_measurable (E : Finset Site) (x : Fin n → Site) : Measurable (obs E x) := by
  unfold obs
  exact Finset.measurable_prod _ fun i _ => (measurable_pi_apply (x i)).comp (replace_measurable E)

private def S (t : Space E) := ∑ i, (t i)^2

private lemma sq_le_S (t : Space E) (i : E) : (t i)^2 ≤ S t :=
  Finset.single_le_sum (f := fun j => (t j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma logW_upper (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (E : Finset Site) (n : ℕ) :
    ∃ C : ℝ, ∀ t : Space E, logW s g m h t + n * S t ≤ C - S t := by
  let K := ∑ i : E, ∑ j : E, J s i j
  let L := K + n + 1
  let D := B s g m + h^2 + (L + 1 - A s g m)^2 / (4 * g)
  have hu (r : ℝ) : single s g m h r + L * r^2 ≤ D := by
    have hsq : (L + 1 - A s g m) * r^2 - g * r^4 ≤ (L + 1 - A s g m)^2 / (4 * g) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2*g*r^2 - (L + 1 - A s g m))]
    unfold single D
    nlinarith [sq_nonneg (h - r), sq_nonneg h, sq_nonneg r]
  refine ⟨∑ _ : E, D, fun t => ?_⟩
  have hj : (∑ i : E, ∑ j : E, J s i j * t i * t j) ≤ K * S t := by
    unfold K
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [sq_nonneg (t i - t j), sq_le_S t i, sq_le_S t j]) (J_nonneg hs i j)
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hu (t i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hl
  rw [logW, Finset.sum_add_distrib]
  unfold S at *
  unfold L at hl
  linarith

private lemma obs_bound (x : Fin n → Site) (t : Space E) :
    ‖obs E x t‖ ≤ Real.exp (n * S t) := by
  rw [obs, norm_prod, Real.exp_nat_mul]
  have he : (Real.exp (S t))^n = ∏ _ : Fin n, Real.exp (S t) := by simp
  rw [he]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  by_cases hi : x i ∈ E
  · rw [replace, dif_pos hi, Real.norm_eq_abs]
    refine le_trans ?_ (Real.add_one_le_exp (S t))
    have ht := sq_le_S t ⟨x i, hi⟩
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t ⟨x i, hi⟩ + 1)],
      by nlinarith [sq_nonneg (t ⟨x i, hi⟩ - 1)]⟩
  · simp only [replace, dif_neg hi, Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le

lemma moment_integrable (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (E : Finset Site) (x : Fin n → Site) :
    Integrable (fun t : Space E => W s g m h t * obs E x t) := by
  obtain ⟨C, hC⟩ := logW_upper hs hg m h E n
  have hi : Integrable (fun t : Space E => ∏ i, Real.exp (-1 * (t i)^2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ (y : ℝ) => Real.exp (-1 * y^2))
      fun _ => integrable_exp_neg_mul_sq one_pos
  refine (hi.const_mul (Real.exp C)).mono' ?_ (ae_of_all _ fun t => ?_)
  · have hw : Measurable (W s g m h (E := E)) := by
      unfold W logW single
      fun_prop
    exact (hw.mul (obs_measurable E x)).aestronglyMeasurable
  · rw [norm_mul, W, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum,
      ← Real.exp_add, ← Finset.mul_sum, neg_one_mul, ← sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_left (obs_bound x t) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hC t)

lemma weight_integrable (hs : s ∈ Set.Ioo (0:ℝ) 1) (hg : 0 < g) (m h : ℝ)
    (E : Finset Site) : Integrable (W s g m h (E := E)) := by
  simpa [obs] using moment_integrable hs hg m h E (fun _ : Fin 0 => 0)

end
end ConformalQFT.Lattice.Griffiths
