import ConformalQFT.WightmanPrimitive

/-! Characters of the positive-time semigroup. Strong continuity excludes
the character supported at time zero for every scalar spectral measure. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped InnerProductSpace ComplexConjugate
namespace ConformalQFT.Spacetime.Spectral
noncomputable section
set_option maxHeartbeats 1200000

lemma linear_halfline {f : ℝ → ℝ} (hz : f 0 = 0)
    (ha : ∀ x ≥ 0, ∀ y ≥ 0, f (x+y) = f x + f y) (hp : ∀ x ≥ 0, 0 ≤ f x)
    {x : ℝ} (hx : 0 ≤ x) : f x = x * f 1 := by
  have hm {a b : ℝ} (h : 0 ≤ a) (hab : a ≤ b) : f a ≤ f b := by
    have he := ha a h (b-a) (sub_nonneg.mpr hab)
    rw [add_sub_cancel] at he
    linarith [hp _ (sub_nonneg.mpr hab)]
  have hn (n : ℕ) (a : ℝ) (ha' : 0 ≤ a) : f (n*a) = n*f a := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,ha _ (by positivity) _ ha',ih,add_mul,one_mul]
  have h1 (n : ℕ) : f n = n*f 1 := by simpa only [mul_one] using hn n 1 zero_le_one
  have hu := hp 1 zero_le_one
  by_contra h
  have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn'⟩ := exists_nat_gt (f 1 / |f x - x*f 1|)
  rw [div_lt_iff₀ hpos,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),← abs_mul] at hn'
  let m := ⌊(n:ℝ)*x⌋₊
  have hL : (m:ℝ) ≤ n*x := Nat.floor_le (by positivity)
  have hR : (n:ℝ)*x < m+1 := Nat.lt_floor_add_one _
  have h₁ := hm (Nat.cast_nonneg m) hL
  have h₂ := hm (mul_nonneg (Nat.cast_nonneg n) hx) hR.le
  rw [h1,hn n _ hx] at h₁
  rw [hn n _ hx,ha _ (Nat.cast_nonneg _) _ zero_le_one,h1] at h₂
  exact hn'.not_ge (abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hR.le hu],
    by linarith [mul_le_mul_of_nonneg_right hL hu]⟩)

private lemma scalar_exp {f : ℝ → ℝ} (hz : f 0 = 1)
    (ha : ∀ x ≥ 0, ∀ y ≥ 0, f (x+y) = f x * f y)
    (hp : ∀ x ≥ 0, f x ∈ Icc (0:ℝ) 1)
    {u : ℝ} (hu : 0 < u) (hfu : f u ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    f x = Real.exp (x * Real.log (f 1)) := by
  have hn (n : ℕ) : f (n*u) = f u ^ n := by
    induction n with
    | zero => simp [hz]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,ha _ (by positivity) _ hu.le,ih,pow_succ]
  have hf (t : ℝ) (ht : 0 ≤ t) : 0 < f t := by
    obtain ⟨n,hn'⟩ := exists_nat_gt (t/u)
    rw [div_lt_iff₀ hu] at hn'
    apply lt_of_le_of_ne (hp t ht).1
    intro h
    have he := ha t ht (n*u-t) (by linarith)
    rw [add_sub_cancel,hn,← h,zero_mul] at he
    exact pow_ne_zero _ hfu he
  have h := linear_halfline (f := fun t => -Real.log (f t)) (by simp [hz])
    (fun a ha' b hb => by
      rw [ha a ha' b hb,Real.log_mul (hf a ha').ne' (hf b hb).ne',neg_add])
    (fun t ht => neg_nonneg.mpr (Real.log_nonpos (hp t ht).1 (hp t ht).2)) hx
  rw [show x * Real.log (f 1) = Real.log (f x) by linarith,Real.exp_log (hf x hx)]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {s : Set (Op H)}

def Heat (D : ℝ → bicomm s) : Prop :=
  (∀ v : H, Tendsto (fun t => (D t).val v) (𝓝[>] 0) (𝓝 v)) ∧ D 0 = 1 ∧
    (∀ t ≥ 0, ∀ u ≥ 0, D (t+u) = D t * D u) ∧
    ∀ t ≥ 0, star (D t) = D t ∧ ‖(D t).val‖ ≤ 1

def energy (D : ℝ → bicomm s) (χ : Characters s) := -Real.log ‖χ (D 1)‖

variable {D : ℝ → bicomm s}

lemma energy_nonneg (h : Heat D) (χ : Characters s) : 0 ≤ energy D χ :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
    ((eval_le χ _).trans (h.2.2.2 _ zero_le_one).2))

lemma energy_measurable [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    (D : ℝ → bicomm s) : Measurable (energy D) :=
  ((continuous_eval (D 1)).norm.measurable.log).neg

lemma eval_heat (h : Heat D) (χ : Characters s) {t : ℝ} (ht : 0 ≤ t) :
    χ (D t) = (‖χ (D t)‖ : ℂ) := by
  have he : D t = star (D (t/2)) * D (t/2) := by
    have h₂ : 0 ≤ t/2 := by positivity
    rw [(h.2.2.2 _ h₂).1,← h.2.2.1 _ h₂ _ h₂,
      add_halves]
  rw [he,map_mul,eval_star,Complex.conj_mul',norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),Complex.ofReal_pow]

def regularHeat (D : ℝ → bicomm s) := {χ : Characters s | χ (D 1) ≠ 0}

lemma regularHeat_open (D : ℝ → bicomm s) : IsOpen (regularHeat D) :=
  isOpen_ne_fun (continuous_eval _) continuous_const

lemma regularHeat_value (h : Heat D) {χ : Characters s} (hχ : χ ∈ regularHeat D) {t : ℝ}
    (ht : 0 ≤ t) : χ (D t) = (Real.exp (-t * energy D χ) : ℂ) := by
  have he := scalar_exp (f := fun u => ‖χ (D u)‖) (by rw [h.2.1,map_one,norm_one])
    (fun x hx y hy => by rw [h.2.2.1 _ hx _ hy,map_mul,norm_mul])
    (fun x hx => ⟨norm_nonneg _,(eval_le χ _).trans (h.2.2.2 _ hx).2⟩)
    zero_lt_one (norm_ne_zero_iff.mpr hχ) ht
  rw [eval_heat h χ ht,he,energy,neg_mul_neg]

lemma heat_spectrum [MeasurableSpace (Characters s)] [BorelSpace (Characters s)]
    {v : H} {μ : Measure (Characters s)} [IsFiniteMeasure μ] (hμ : Rep s v μ)
    (h : Heat D) : ∀ᵐ χ ∂μ, ∀ t ≥ (0:ℝ), χ (D t) = (Real.exp (-t * energy D χ) : ℂ) := by
  filter_upwards [hμ.ae_nonzero (fun n => D (stepSize n)) ((h.1 v).comp step_tendsto)] with χ hχ
  obtain ⟨n,hn⟩ := hχ
  intro t ht
  have he := scalar_exp (f := fun u => ‖χ (D u)‖) (by rw [h.2.1,map_one,norm_one])
    (fun x hx y hy => by rw [h.2.2.1 _ hx _ hy,map_mul,norm_mul])
    (fun x hx => ⟨norm_nonneg _,(eval_le χ _).trans (h.2.2.2 _ hx).2⟩)
    (show 0 < stepSize n by unfold stepSize; positivity) (norm_ne_zero_iff.mpr hn) ht
  rw [eval_heat h χ ht,he,energy,neg_mul_neg]

end
end ConformalQFT.Spacetime.Spectral
