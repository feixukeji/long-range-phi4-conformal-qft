import ConformalPhi4.Limit.ScaleDerivative

/-! 伸缩轨道上的局部一致混合矩。用同一直线的差商逼近各截断与极限的导数，
因而不必取依赖参数的测度耦合。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Abstract (lap HasExp scale)
variable {v w ν : Law} {f k : Test} {h B : ℝ}

lemma ratio_error {a b x y : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |x/a-y/b| ≤ |x-y| + |y| * |a-b| := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  rw [show x/a-y/b = (x-y)/a - y*(a-b)/(a*b) by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_of_pos ha',abs_of_pos (mul_pos ha' hb')]
  exact add_le_add (div_le_self (abs_nonneg _) ha)
    (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (one_le_mul_of_one_le_of_one_le ha hb))

lemma response_near [IsProbabilityMeasure v] [IsProbabilityMeasure w]
    (hv : HasExp v) (hw : HasExp w) (hf : HasCompactSupport f) (hk : HasCompactSupport k)
    (hB : 0 ≤ B) (h₁ : 1 ≤ lap v f) (h₂ : 1 ≤ lap w f)
    (bv : ∀ c : ℝ, |c| ≤ 3 → lap v (f+c • k) ≤ B)
    (bw : ∀ c : ℝ, |c| ≤ 3 → lap w (f+c • k) ≤ B)
    (hp : 0 < h) (hh : h ≤ 1) (h₀ : |lap v f - lap w f| ≤ h^2)
    (h₃ : |lap v (f+h • k) - lap w (f+h • k)| ≤ h^2) :
    |response v f k - response w f k| ≤ h * (6*B+2) := by
  have hab : |h| ≤ 1 := by rwa [abs_of_pos hp]
  have hv' := abs_le.mp (lap_error hv hf hk bv hab)
  have hw' := abs_le.mp (lap_error hw hf hk bw hab)
  have h₄ : |mixedMoment v f k - mixedMoment w f k| ≤ h * (4*B+2) := by
    rw [← mul_le_mul_iff_right₀ hp,← abs_of_pos hp,← abs_mul,abs_le,abs_of_pos hp]
    constructor <;> linarith only [hv'.1,hv'.2,hw'.1,hw'.2,(abs_le.mp h₀).1,
      (abs_le.mp h₀).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]
  exact (ratio_error h₁ h₂).trans ((add_le_add h₄
    (mul_le_mul (mixed_bound hw hf hk bw) (h₀.trans (pow_le_of_le_one hp.le hh (by decide)))
      (abs_nonneg _) (add_nonneg hB hB))).trans_eq (by ring))

/-- 固定轨道上从命题 4.1 得到的测度结论。 -/
structure MomentLimit (z : ℕ → ℕ → Law) (ν : Law) : Prop where
  prob : IsProbabilityMeasure ν
  probAt : ∀ i, IsProbabilityMeasure (Function.uncurry z i)
  weak : WeakLim (Function.uncurry z) atTop ν
  limit : LaplaceLimit (Function.uncurry z) atTop (lap ν)
  bounds : ∀ R M : ℝ, 0 ≤ M → ∃ B : ℝ, 0 < B ∧
    ∀ f : Test, BoundedTest R M f →
      (1 ≤ lap ν f ∧ lap ν f ≤ B) ∧ ∀ n m, 1 ≤ lap (z n m) f ∧ lap (z n m) f ≤ B
  uniform : ∀ S, Tests S → ∀ δ > (0:ℝ), ∀ᶠ i : ℕ × ℕ in atTop,
    ∀ f ∈ S, |lap (z i.1 i.2) f - lap ν f| < δ

variable {z : ℕ → ℕ → Law}

lemma MomentLimit.exp (H : MomentLimit z ν) : HasExp ν := by
  have := H.prob
  have := H.probAt
  exact (H.limit.identify H.weak).1

lemma MomentLimit.bound (H : MomentLimit z ν) (n m : ℕ) : LapBound (z n m) := by
  intro R M hM
  obtain ⟨B,_,hb⟩ := H.bounds R M hM
  exact ⟨B,fun f hf => (hb f hf).2 n m⟩

theorem MomentLimit.mixed (H : MomentLimit z ν) (Δ : ℝ) (hf : HasCompactSupport f) :
    TendstoLocallyUniformlyOn
      (fun (i : ℕ × ℕ) t => response (z i.1 i.2) (scale Δ t f) (tangent Δ (scale Δ t f)))
      (fun t => response ν (scale Δ t f) (scale Δ t (tangent Δ f))) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  have hs := scaleLines_tests Δ hf hK
  obtain ⟨R,M,hM,hb⟩ := hs.bounds
  obtain ⟨B,hB,hh⟩ := H.bounds R M hM.le
  have := H.prob
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let h := min 1 (δ/2 / (6*B+2))
  have hp : 0 < h := by unfold h; positivity
  have hu : h ≤ 1 := min_le_left _ _
  have hd : h * (6*B+2) ≤ δ/2 := (le_div_iff₀ (by positivity : 0 < 6*B+2)).mp (min_le_right _ _)
  filter_upwards [H.uniform _ hs (h^2) (by positivity)] with i hi
  intro t ht
  have := show IsProbabilityMeasure (z i.1 i.2) from H.probAt i
  have := H.probAt i
  have h₀ := hh _ (hb _ (scaleLines_base Δ f ht)).1
  have h₁ c hc := hh _ (hb _ (scaleLines_mem Δ f ht (h := c) hc)).1
  have h₂ : |h| ≤ 3 := by rw [abs_of_pos hp]; linarith
  rw [dist_comm,Real.dist_eq,tangent_scale _ _ hf]
  exact (response_near (H.limit.1 i) H.exp (scale_cs Δ t hf)
    (scale_cs Δ t (direction_compact Δ 1 0 hf)) hB.le (h₀.2 i.1 i.2).1 h₀.1.1
    (fun c hc => ((h₁ c hc).2 _ _).2) (fun c hc => (h₁ c hc).1.2) hp hu
    (hi _ (scaleLines_base Δ f ht)).le (hi _ (scaleLines_mem Δ f ht h₂)).le).trans_lt
      (hd.trans_lt (half_lt_self hδ))

def MomentLimit.dilation (H : MomentLimit z ν) (Δ : ℝ) (hf : HasCompactSupport f) :
    Abstract.DilationMoments ν Δ f (fun t n m =>
      response (z n m) (scale Δ t f) (tangent Δ (scale Δ t f))) where
  F := fun i t => Real.log (lap (z i.1 i.2) (scale Δ t f))
  limit := fun t => response ν (scale Δ t f) (scale Δ t (tangent Δ f))
  derivative n m t := by
    have := show IsProbabilityMeasure (z n m) from H.probAt (n,m)
    have := H.probAt (n,m)
    exact response_deriv (H.limit.1 (n,m)) (H.bound n m) hf Δ t
  moment t := by
    have := H.prob
    exact (H.limit.2 _ (scale_cs Δ t hf)).log (integral_exp_pos (H.exp _ (scale_cs Δ t hf))).ne'
  mixed := H.mixed Δ hf

end
end ConformalPhi4.Limit
