import ConformalPhi4.BMS.AnalyticInput

/-! 沿许可复直线对抽取系数求导。直线原点不必在许可域；
从内点和另一个许可点重建每一个平移平均的仿射表达式。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Line
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}
    {K₁ K Kᵥ C A κ κ' c G ε d p δ η : ℝ}
    {D : CovarianceData K₁ σ L ε} {M : FluctuationLaw D}
    {u v : StepInput σ hσ} {U : Set ℂ}
local notation "V" => Field σ hσ X

lemma average (hl : 0 < L) (_hc : 0 < c) (_hd : 0 < d)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d p D M)
    (hu : InStepRange n L A A κ c ε d δ η u) (hx : IsPoly L 0 X) :
    (∀ φ : V, Integrable (fun ζ => u.R X (restrictSmooth σ hσ X ζ + φ)) M.P) ∧
    ContDiff ℝ n (averagedR M.P (restrictSmooth σ hσ X) (u.R X)) := by
  obtain ⟨f,hf⟩ := hu.regular X hx
  have hb : zeroFieldNorm n (referenceRadius L ε) f ≠ ⊤ := by
    rw [hf]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm hl le_rfl hx _).trans hu.zeroActivity)
  have hF : fieldNorm n (activityRadius c d) κ f ≠ ⊤ := by
    rw [hf]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm hl le_rfl hx _).trans hu.activity)
  have ht := H.taylorFluctuation 0 X hx f (ENNReal.add_ne_top.mpr
    ⟨hb,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF⟩)
  rw [← hf]
  exact ⟨ht.1,ht.2.1⟩

lemma second_point (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ w ∈ U, w ≠ z := by
  have h : ∀ᶠ w in 𝓝[≠] z, w ∈ U := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)
  exact (h.and eventually_mem_nhdsWithin).exists

lemma average_line (hl : 0 < L) (hc : 0 < c) (hd : 0 < d)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d p D M)
    (hU : IsOpen U) (hu : ∀ z ∈ U, InStepRange n L A A κ c ε d δ η (affineInput u v z))
    (hx : IsPoly L 0 X) (f : V) (j : ℕ) (hj : j ≤ n) :
    DifferentiableOn ℂ (fun z => iteratedDeriv j (fun t : ℝ =>
      averagedR M.P (restrictSmooth σ hσ X) ((affineInput u v z).R X) (t • f)) 0) U := by
  intro z hz
  obtain ⟨w,hw,hwz⟩ := second_point hU hz
  let a (y : ℂ) := (y-z)/(w-z)
  let F (y : ℂ) (t : ℝ) :=
    averagedR M.P (restrictSmooth σ hσ X) ((affineInput u v y).R X) (t • f)
  have hdiff (y) (hy : y ∈ U) : ContDiff ℝ j (F y) :=
    ((average hl hc hd H (hu y hy) hx).2.comp (contDiff_id.smul contDiff_const)).of_le
      (by exact_mod_cast hj)
  have eq (y : ℂ) : F y = (1-a y) • F z + a y • F w := by
    funext t
    simp only [F,averagedR,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (((average hl hc hd H (hu z hz) hx).1 _).const_mul _)
        (((average hl hc hd H (hu w hw) hx).1 _).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [affineInput,a]
    have hn := sub_ne_zero.mpr hwz
    field_simp
    ring
  have hjet (y : ℂ) : iteratedDeriv j (F y) 0 =
      (1-a y)*iteratedDeriv j (F z) 0 + a y*iteratedDeriv j (F w) 0 := by
    have hz' : ContDiff ℝ j ((1-a y) • F z) := (hdiff z hz).const_smul (1-a y)
    have hw' : ContDiff ℝ j (a y • F w) := (hdiff w hw).const_smul (a y)
    rw [eq y,iteratedDeriv_add hz'.contDiffAt hw'.contDiffAt,iteratedDeriv_const_smul_field,
      iteratedDeriv_const_smul_field,smul_eq_mul,smul_eq_mul]
  change DifferentiableWithinAt ℂ (fun y => iteratedDeriv j (F y) 0) U z
  rw [funext hjet]
  unfold a
  fun_prop

variable (hn : 9 ≤ n) (hl : 0 < L) (hc : 0 < c) (hd : 0 < d)
    (H : LocalEstimates n K₁ K Kᵥ C A κ κ' c (1/8) G σ L hσ ε d p D M)
    (hU : IsOpen U) (hu : ∀ z ∈ U, InStepRange n L A A κ c ε d δ η (affineInput u v z))
include hn hl hc hd H hU hu

theorem coeff (hx : IsPoly L 0 X) (j : Fin 6) :
    DifferentiableOn ℂ (fun z => stepRCoef L ε D.cov M.P (affineInput u v z) X j) U := by
  let J := fun i (f : V) z => iteratedDeriv i (fun t : ℝ =>
    averagedR M.P (restrictSmooth σ hσ X) ((affineInput u v z).R X) (t • f)) 0
  have h₀ (f) : DifferentiableOn ℂ (J 0 f) U :=
    average_line hl hc hd H hU hu hx _ _ (by omega)
  have h₂ (f) : DifferentiableOn ℂ (J 2 f) U :=
    average_line hl hc hd H hU hu hx _ _ (by omega)
  have h₄ (f) : DifferentiableOn ℂ (J 4 f) U :=
    average_line hl hc hd H hU hu hx _ _ (by omega)
  let Y := fun i => restrictSmooth σ hσ X (crdF i (bar X i))
  let e := restrictSmooth σ hσ X (cst 1)
  let b := (L:ℝ)^(-(3-ε)/2) * D.cov.Cp 0
  change DifferentiableOn ℂ (fun z =>
    remainderCoefficients X.card (u.g + z*v.g) (u.m + z*v.m) b (J 0 e z)
      (J 2 e z) (J 4 e z) (fun i => (J 2 (e+Y i) z - J 2 e z - J 2 (Y i) z)/2) j) U
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [remainderCoefficients,Matrix.cons_val] <;> fun_prop

theorem couplings (ho : Odd L) (w : WeightedKernels) :
    let out := fun z => concreteStep L ho (scalingDimension ε) D.cov M.P id w (affineInput u v z)
    AnalyticOnNhd ℂ (fun z => (out z).g) U ∧ AnalyticOnNhd ℂ (fun z => (out z).m) U := by
  intro out
  let a := fun z => stepRCoef L ε D.cov M.P (affineInput u v z)
  have hsum (j : Fin 6) : DifferentiableOn ℂ (fun z => ∑ X ∈ sm L FSp.Δ₀, a z X j) U := by
    exact DifferentiableOn.fun_sum fun X hx =>
      coeff hn hl hc hd H hU hu ((mem_sm_iff hl).mp hx).1 j
  have hct : -(2*scalingDimension ε) = -(3-ε)/2 := by unfold scalingDimension; ring
  have heq (z) :
      ((out z).g,(out z).m) =
        nextCouplings L (scalingDimension ε) D.cov (u.g+z*v.g) (u.m+z*v.m) (a z) := by
    simp only [out,concreteStep,hct,a,affineInput,id_eq]
    rfl
  have he : DifferentiableOn ℂ (fun z => ((out z).g,(out z).m)) U := by
    rw [funext heq]
    have h1 := hsum 0
    have h2 := hsum 1
    have haux {g m A₄ A₂ : ℂ → ℂ} (b₁ b₂ b₃ b₄ b₅ : ℂ)
        (hg : DifferentiableOn ℂ g U) (hm : DifferentiableOn ℂ m U)
        (h₄ : DifferentiableOn ℂ A₄ U) (h₂ : DifferentiableOn ℂ A₂ U) :
        DifferentiableOn ℂ (fun z =>
          (b₁*g z - b₃*(b₁*g z)^2 - b₁*A₄ z,
            b₂*m z - b₄*(b₁*g z)^2 - b₂*A₂ z - b₅*(b₁*A₄ z))) U := by
      fun_prop
    unfold nextCouplings
    exact haux _ _ _ _ _ (g := fun z => u.g + z*v.g) (m := fun z => u.m + z*v.m)
      (by fun_prop) (by fun_prop) h1 h2
  exact ⟨he.fst.analyticOnNhd hU,he.snd.analyticOnNhd hU⟩

end
end ConformalPhi4.BMS.Order.Line
