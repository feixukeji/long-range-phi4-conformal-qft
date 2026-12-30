import ConformalPhi4.Limit.Input
import ConformalPhi4.Abstract.Interface

/-! 有界连续截断把 WeakLim 提升到指数和一阶混合矩。
允许任意非平凡滤子，包括抽取聚点时使用的细化滤子。 -/
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace ConformalPhi4.Limit
noncomputable section
open Abstract (lap HasExp)
abbrev Law := Measure (Field R3)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {ν : ι → Law} {μ : Law}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure μ]
  {F : Field R3 → ℝ} {B : ℝ}

def cap (hc : Continuous F) (hp : ∀ x, 0 ≤ F x) (n : ℕ) : Field R3 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (F x) (n:ℝ))
    (hc.min continuous_const) n fun x => by
      rw [Real.norm_of_nonneg (le_min (hp x) (by positivity))]
      exact min_le_right _ _

lemma cap_pos (hc : Continuous F) (hp : ∀ x, 0 ≤ F x) (n : ℕ) (x) :
    0 ≤ cap hc hp n x := le_min (hp x) (Nat.cast_nonneg _)

lemma weak_integrable (hw : WeakLim ν l μ) (hc : Continuous F) (hp : ∀ x, 0 ≤ F x)
    (hi : ∀ i, Integrable F (ν i)) (hb : ∀ᶠ i in l, ∫ φ, F φ ∂ν i ≤ B) :
    Integrable F μ ∧ ∫ φ, F φ ∂μ ≤ B := by
  let f := cap hc hp
  have hcap (n) : ∫ φ, f n φ ∂μ ≤ B := by
    apply le_of_tendsto (hw (f n))
    filter_upwards [hb] with i h
    exact (integral_mono ((f n).integrable _) (hi i) (fun x => min_le_left _ _)).trans h
  have he (x) : ENNReal.ofReal (F x) = ⨆ n, ENNReal.ofReal (f n x) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (F x)
    refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun k =>
      ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le)
  have hl : ∫⁻ φ, ENNReal.ofReal (F φ) ∂μ ≤ ENNReal.ofReal B := by
    simp_rw [he]
    rw [lintegral_iSup (fun n => (f n).continuous.measurable.ennreal_ofReal)
      (fun _ _ h x => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((f n).integrable _)
      (Eventually.of_forall (cap_pos hc hp n))]
    exact ENNReal.ofReal_le_ofReal (hcap n)
  have hu : Integrable F μ := ⟨hc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  have hn : 0 ≤ B := (integral_nonneg (cap_pos hc hp 0)).trans (hcap 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hp)] at hl
  exact ⟨hu,(ENNReal.ofReal_le_ofReal_iff hn).mp hl⟩

lemma cap_error (hc : Continuous F) (hp : ∀ x, 0 ≤ F x) (hi : Integrable F μ)
    (hs : Integrable (fun x => (F x)^2) μ) (hb : ∫ x, (F x)^2 ∂μ ≤ B)
    {n : ℕ} (hn : 0 < n) :
    dist (∫ x, F x ∂μ) (∫ x, cap hc hp n x ∂μ) ≤ B/n := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm (x) : cap hc hp n x ≤ F x := min_le_left _ _
  have hv := (cap hc hp n).integrable μ
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (integral_mono hv hi hm)),← integral_sub hi hv]
  refine le_trans ?_ (div_le_div_of_nonneg_right hb hnp.le)
  rw [← integral_div]
  refine integral_mono (hi.sub hv) (hs.div_const _) fun x => ?_
  change F x - min (F x) (n:ℝ) ≤ (F x)^2 / n
  rw [le_div_iff₀ hnp]
  rcases le_total (F x) (n:ℝ) with h|h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith [sq_nonneg (F x - n)]

theorem weak_moment (hw : WeakLim ν l μ) (hc : Continuous F) (hp : ∀ x, 0 ≤ F x)
    (hi : ∀ i, Integrable F (ν i)) (hs : ∀ i, Integrable (fun x => (F x)^2) (ν i))
    (hb : ∀ᶠ i in l, ∫ φ, (F φ)^2 ∂ν i ≤ B) :
    Integrable F μ ∧ Tendsto (fun i => ∫ x, F x ∂ν i) l (𝓝 (∫ x, F x ∂μ)) := by
  obtain ⟨hu,hm⟩ := weak_integrable hw (hc.pow 2) (fun _ => sq_nonneg _) hs hb
  have hμ : Integrable F μ := by
    refine ((integrable_const (1:ℝ)).add hu).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hp x)]
    change F x ≤ 1 + (F x)^2
    nlinarith [sq_nonneg (F x - 1)]
  refine ⟨hμ,Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  have h3 : 0 < δ/3 := by positivity
  obtain ⟨n,hn,hN⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat B).eventually_lt_const h3)).exists
  have ht := Metric.tendsto_nhds.mp (hw (cap hc hp n)) (δ/3) h3
  filter_upwards [hb,ht] with i h h'
  exact (dist_triangle4 _ (∫ x, cap hc hp n x ∂ν i) (∫ x, cap hc hp n x ∂μ) _).trans_lt
    (by rw [dist_comm (∫ x, cap hc hp n x ∂μ)]; linarith [cap_error hc hp (hi i) (hs i) h hn,
      cap_error hc hp hμ hu hm hn])

def LaplaceLimit (ν : ι → Law) (l : Filter ι) (Z : Test → ℝ) :=
  (∀ i, HasExp (ν i)) ∧ ∀ f : Test, HasCompactSupport f →
    Tendsto (fun i => lap (ν i) f) l (𝓝 (Z f))

variable {Z : Test → ℝ} {f g : Test}

omit [l.NeBot] [∀ i, IsProbabilityMeasure (ν i)] in
lemma LaplaceLimit.eventually (h : LaplaceLimit ν l Z) (hf : HasCompactSupport f) :
    ∀ᶠ i in l, lap (ν i) f ≤ Z f + 1 := (h.2 f hf).eventually_le_const (lt_add_one _)

lemma exp_sq (f : Test) (φ : Field R3) :
    Real.exp (φ f)^2 = Real.exp (φ (f+f)) := by rw [map_add,Real.exp_add,sq]

theorem LaplaceLimit.identify (h : LaplaceLimit ν l Z) (hw : WeakLim ν l μ) :
    HasExp μ ∧ ∀ f : Test, HasCompactSupport f → lap μ f = Z f := by
  have H (f : Test) (hf : HasCompactSupport f) : Integrable (fun φ => Real.exp (φ f)) μ ∧
      lap μ f = Z f := by
    have hf' : HasCompactSupport (f+f : Test) := hf.add hf
    obtain ⟨hi,ht⟩ := weak_moment hw (FieldBorel.cont_ev f).rexp (fun _ => (Real.exp_pos _).le)
      (fun i => h.1 i f hf)
      (fun i => by simp only [exp_sq]; exact h.1 i _ hf')
      (B := Z (f+f)+1) (by simp only [exp_sq]; exact h.eventually hf')
    exact ⟨hi,tendsto_nhds_unique ht (h.2 _ hf)⟩
  exact ⟨fun f hf => (H _ hf).1,fun f hf => (H _ hf).2⟩

def positivePart (f g : Test) (φ : Field R3) := max (φ g) 0 * Real.exp (φ f)

lemma LaplaceLimit.positive (h : LaplaceLimit ν l Z) (hw : WeakLim ν l μ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    Integrable (positivePart f g) μ ∧ Tendsto (fun i => ∫ x, positivePart f g x ∂ν i)
      l (𝓝 (∫ x, positivePart f g x ∂μ)) := by
  have hc : Continuous (positivePart f g) :=
    ((FieldBorel.cont_ev g).max continuous_const).mul (FieldBorel.cont_ev f).rexp
  have hp (φ) : 0 ≤ positivePart f g φ := mul_nonneg (le_max_right ..) (Real.exp_pos _).le
  have h₁ (φ : Field R3) : positivePart f g φ ≤ Real.exp (φ (g+f)) := by
    rw [map_add,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (max_le ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) (Real.exp_pos _).le) (Real.exp_pos _).le
  let t := g+f+(g+f)
  have ht : HasCompactSupport t := (hg.add hf).add (hg.add hf)
  have h₂ (φ : Field R3) : positivePart f g φ ^ 2 ≤ Real.exp (φ t) :=
    (pow_le_pow_left₀ (hp _) (h₁ _) 2).trans_eq (exp_sq _ _)
  have hi (i) := (h.1 i _ (show HasCompactSupport (g+f : Test) from hg.add hf)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun φ =>
      (Real.norm_of_nonneg (hp φ)).le.trans (h₁ φ))
  have hs (i) := (h.1 i _ ht).mono' (hc.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun φ => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h₂ φ))
  refine weak_moment hw hc hp hi hs (B := Z t + 1) ?_
  filter_upwards [h.eventually ht] with i hi
  exact (integral_mono (hs i) (h.1 i _ ht) h₂).trans hi

def mixedMoment (μ : Law) (f g : Test) := ∫ φ, φ g * Real.exp (φ f) ∂μ
def response (μ : Law) (f g : Test) := mixedMoment μ f g / lap μ f

theorem LaplaceLimit.mixed (h : LaplaceLimit ν l Z) (hw : WeakLim ν l μ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    Integrable (fun φ => φ g * Real.exp (φ f)) μ ∧
    Tendsto (fun i => mixedMoment (ν i) f g) l (𝓝 (mixedMoment μ f g)) ∧
    Tendsto (fun i => response (ν i) f g) l (𝓝 (response μ f g)) := by
  have he : (fun φ : Field R3 => φ g * Real.exp (φ f)) =
      positivePart f g - positivePart f (-g) := by
    funext φ
    simp only [positivePart,Pi.sub_apply,map_neg,← sub_mul]
    rcases le_total 0 (φ g) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have hn : HasCompactSupport (-g : Test) := hg.neg
  obtain ⟨hi,ht⟩ := h.positive hw hf hg
  obtain ⟨hj,hu⟩ := h.positive hw hf hn
  have hx (i) : WeakLim (fun _ : Unit => ν i) (pure ()) (ν i) := fun _ => tendsto_const_nhds
  have hy (i) : LaplaceLimit (fun _ : Unit => ν i) (pure ()) (lap (ν i)) :=
    ⟨fun _ => h.1 i,fun _ _ => tendsto_const_nhds⟩
  have hh : Tendsto (fun i => mixedMoment (ν i) f g) l (𝓝 (mixedMoment μ f g)) := by
    unfold mixedMoment
    simp_rw [fun φ => congrFun he φ,Pi.sub_apply,integral_sub hi hj]
    exact (ht.sub hu).congr fun i => (integral_sub
      ((hy i).positive (hx i) hf hg).1 ((hy i).positive (hx i) hf hn).1).symm
  obtain ⟨ha,hz⟩ := h.identify hw
  have hh' := h.2 f hf
  rw [← hz f hf] at hh'
  exact ⟨he ▸ hi.sub hj,hh,hh.div hh' (integral_exp_pos (ha f hf)).ne'⟩

end
end ConformalPhi4.Limit
