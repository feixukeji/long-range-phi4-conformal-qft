import ConformalPhi4.UV.Marked.Phase

/-! 给定精度后，只需有限多个实 Laplace 数据。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Complex (I)
set_option maxHeartbeats 1500000

def poly (n i : ℕ) (t x : ℝ) := (factor (x/n))^i * (Real.exp (t*x):ℂ)

lemma poly_step (n i : ℕ) (t x : ℝ) :
    poly n (i+1) t x = (1-I) * poly n i t x + I * poly n i (t+1/n) x := by
  unfold poly
  rw [add_mul,show 1/(n:ℝ)*x = x/n by ring,Real.exp_add,Complex.ofReal_mul,pow_succ]
  unfold factor
  ring

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure E} {ν : Measure F} {X : E → ℝ} {Y : F → ℝ}

def fits (μ : Measure E) (X : E → ℝ) (t : ℝ) := Integrable (fun x => Real.exp (t*X x)) μ
def lap (μ : Measure E) (X : E → ℝ) (t : ℝ) := ∫ x, Real.exp (t*X x) ∂μ
def evalPoly (μ : Measure E) (X : E → ℝ) (n i : ℕ) (t : ℝ) :=
  ∫ x, poly n i t (X x) ∂μ

def matchAt (μ : Measure E) (X : E → ℝ) (ν : Measure F) (Y : F → ℝ) (δ t : ℝ) :=
  fits μ X t ∧ fits ν Y t ∧ |lap μ X t - lap ν Y t| ≤ δ

lemma poly_integral {n i : ℕ} {t : ℝ} (ha : Integrable (fun x => poly n i t (X x)) μ)
    (hb : Integrable (fun x => poly n i (t+1/n) (X x)) μ) :
    Integrable (fun x => poly n (i+1) t (X x)) μ ∧
    evalPoly μ X n (i+1) t = (1-I)*evalPoly μ X n i t + I*evalPoly μ X n i (t+1/n) := by
  simp_rw [evalPoly,poly_step]
  have h₁ := ha.const_mul (1-I)
  have h₂ := hb.const_mul I
  exact ⟨h₁.add h₂,by rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]⟩

theorem poly_match (n i : ℕ) (t : ℝ) :
    ∃ S : Finset ℝ, ∀ (μ : Measure E) (X : E → ℝ) (ν : Measure F) (Y : F → ℝ), ∀ δ ≥ (0:ℝ), (∀ a ∈ S, matchAt μ X ν Y δ a) →
      Integrable (fun x => poly n i t (X x)) μ ∧ Integrable (fun x => poly n i t (Y x)) ν ∧
      ‖evalPoly μ X n i t - evalPoly ν Y n i t‖ ≤ 3^i * δ := by
  classical
  induction i generalizing t with
  | zero =>
    refine ⟨{t},fun μ X ν Y δ _ h => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := h t (mem_singleton_self t)
    simp only [evalPoly,poly,pow_zero,one_mul,integral_complex_ofReal,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact ⟨Integrable.ofReal h₁,Integrable.ofReal h₂,h₃⟩
  | succ i ih =>
    obtain ⟨S,hs⟩ := ih t
    obtain ⟨T,ht⟩ := ih (t+1/n)
    refine ⟨S ∪ T,fun μ X ν Y δ hd h => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hs μ X ν Y δ hd (fun _ ha => h _ (mem_union_left _ ha))
    obtain ⟨h₄,h₅,h₆⟩ := ht μ X ν Y δ hd (fun _ ha => h _ (mem_union_right _ ha))
    obtain ⟨a,ha⟩ := poly_integral h₁ h₄
    obtain ⟨b,hb⟩ := poly_integral h₂ h₅
    refine ⟨a,b,?_⟩
    rw [ha,hb,add_sub_add_comm,← mul_sub,← mul_sub,pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
    have hh := norm_sub_le (1:ℂ) I
    rw [norm_one,Complex.norm_I] at hh
    exact (add_le_add (mul_le_mul hh h₃ (norm_nonneg _) (by norm_num)) h₆).trans_eq (by ring)

def fourier (μ : Measure E) (X : E → ℝ) := ∫ x, phase (X x) ∂μ

lemma phase_int [IsProbabilityMeasure μ] (hm : Measurable X) :
    Integrable (fun x => phase (X x)) μ :=
  Integrable.of_bound ((show Continuous phase by unfold phase; fun_prop).measurable.comp hm).aestronglyMeasurable
    1 (ae_of_all _ fun _ => (phase_norm _).le)

lemma poly_near [IsProbabilityMeasure μ] (hm : Measurable X) {n : ℕ} (hn : 0 < n)
    (hi : Integrable (fun x => poly n n 0 (X x)) μ) (h : fits μ X 2) (h' : fits μ X (-2)) :
    dist (evalPoly μ X n n 0) (fourier μ X) ≤ 4/n * (lap μ X 2 + lap μ X (-2)) := by
  rw [dist_eq_norm,evalPoly,fourier,← integral_sub hi (phase_int hm)]
  unfold fits at h h'
  refine (norm_integral_le_of_norm_le ((h.add h').const_mul (4/(n:ℝ)))
    (ae_of_all _ fun x => ?_)).trans ?_
  · simp only [poly,zero_mul,Real.exp_zero,Complex.ofReal_one,mul_one,Pi.add_apply]
    exact phase_error _ hn
  · simp only [Pi.add_apply,integral_const_mul,integral_add h h',lap]
    exact le_rfl

theorem finite_probe (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset ℝ, ∃ η > (0:ℝ), ∀ (μ : Measure E) [IsProbabilityMeasure μ] (X : E → ℝ)
      (ν : Measure F) [IsProbabilityMeasure ν] (Y : F → ℝ),
      Measurable X → Measurable Y → lap μ X 2 + lap μ X (-2) ≤ B →
      (∀ t ∈ S, matchAt μ X ν Y η t) → dist (fourier μ X) (fourier ν Y) ≤ δ := by
  classical
  have ht : Tendsto (fun n : ℕ => 4/(n:ℝ) * (B+B+2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).mul_const (B+B+2)
  obtain ⟨n,hn,hc⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const (half_pos hd))).exists
  obtain ⟨S,hS⟩ := poly_match (E := E) (F := F) n n 0
  let η := min 1 (δ/2/3^n)
  have hp : 0 < η := by unfold η; positivity
  refine ⟨insert 2 (insert (-2) S),η,hp,fun μ _ X ν _ Y hx hy hb h => ?_⟩
  obtain ⟨a,b,h₁⟩ := h 2 (by simp)
  obtain ⟨a',b',h₂⟩ := h (-2) (by simp)
  obtain ⟨i,j,hij⟩ := hS μ X ν Y η hp.le (fun u hu => h u (by simp [hu]))
  have h₃ : lap ν Y 2 + lap ν Y (-2) ≤ B+2 := by
    linarith only [hb,(abs_le.mp h₁).1,(abs_le.mp h₂).1,show η ≤ 1 from min_le_left ..]
  have h₄ : 3^n * η ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (3:ℝ)^n)).mp (min_le_right ..)
  have ha := (poly_near hx hn i a a').trans
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4/(n:ℝ)))
  have hu := (poly_near hy hn j b b').trans
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4/(n:ℝ)))
  rw [dist_comm] at ha
  rw [← dist_eq_norm] at hij
  refine (dist_triangle4 _ (evalPoly μ X n n 0) (evalPoly ν Y n n 0) _).trans ?_
  linarith only [ha,hu,hij,h₄,hc]

end
end ConformalPhi4.Flow.FC.UV.Marked
