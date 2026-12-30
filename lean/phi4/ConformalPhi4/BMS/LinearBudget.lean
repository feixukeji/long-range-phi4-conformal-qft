import ConformalPhi4.BMS.CouplingGap
import ConformalPhi4.BMS.LinearBound

/-! 数值余量。线性项在四阶 Schwarz 圆盘上再次出现，在那里只需
较粗的两条界。最终估计保留完整的线性收缩系数和交叉项。 -/

open MeasureTheory Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {n σ L : ℕ} {hσ : 2 ≤ σ} {K A B C c κ ε d δ η : ℝ}
  {u : StepInput σ hσ}

def rough (K C A : ℝ) := K * (A+C*A)

lemma rough_pos (hK : 0 < K) (hC : 0 < C) (hA : 0 < A) : 0 < rough K C A := by
  unfold rough
  positivity

theorem rough_bounds (hK : 0 < K) (hC : 0 < C) (hA : 0 < A) (hL : 1 ≤ L)
    (he : ε ≤ 1) (hd : d ∈ Set.Ioc (0:ℝ) 1) (hη : η ≤ 3/16)
    (hu : InStepRange n L A A κ c ε d δ η u)
    {s t : ℝ≥0∞} (hf : s ≤ ENNReal.ofReal (K*(L:ℝ)^(-(1-ε)/2)) *
      globalFieldNorm n L 0 0 (activityRadius c d) κ u.R)
    (hz : t ≤ ENNReal.ofReal (K*(L:ℝ)^(-(1-ε)/2)) *
      (globalZeroNorm n L 0 0 (referenceRadius L ε) u.R +
       ENNReal.ofReal (C*d^(9/4:ℝ)) * globalFieldNorm n L 0 0 (activityRadius c d) κ u.R)) :
    s ≤ ENNReal.ofReal (rough K C A*d^(9/16:ℝ)) ∧
    t ≤ ENNReal.ofReal (rough K C A*d^(33/16:ℝ)) := by
  have hp := hd.1
  have hb : ENNReal.ofReal (K*(L:ℝ)^(-(1-ε)/2)) ≤ ENNReal.ofReal K :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by linarith)))
  constructor
  · refine hf.trans ((mul_le_mul hb hu.activity zero_le zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    unfold rough
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by linarith)) (by positivity) (by positivity)) hK.le
  · refine hz.trans ((mul_le_mul hb (add_le_add hu.zeroActivity
      (mul_le_mul_of_nonneg_left hu.activity zero_le)) zero_le zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C*d^(9/4:ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    unfold rough
    rw [mul_assoc K,add_mul,show C*d^(9/4:ℝ)*(A*d^(3/4-η)) =
      C*A*d^((9/4:ℝ)+(3/4-η)) by rw [Real.rpow_add hp]; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hd.2 (by linarith)) hA.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hd.2
        (by linarith)) (by positivity))) hK.le

lemma relax {x a b : ℝ} (ha : a ≤ b) (hx : 0 ≤ x) :
    ENNReal.ofReal (a*x) ≤ ENNReal.ofReal (b*x) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hx)

def jointPrice (r B C K T A : ℝ) := totalCost r B C (max C (rough K T A))

lemma jointPrice_pos {r T : ℝ} (hr : 0 < r) (hb : 0 < B) (hc : 0 < C) :
    0 < jointPrice r B C K T A :=
  totalCost_pos hr hb.le hc.le (hc.trans_le (le_max_left ..))

theorem finish {T r : ℝ} (hs : 4 ≤ σ) (ho : Odd L)
    (hK : 0 < K) (hT : 0 < T) (hA : 0 < A) (hc : 0 < c)
    (hr : 0 < r) (hb : 0 < B) (hC : 0 < C) (he : ε ∈ Set.Ioc (0:ℝ) 1)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hη : η ≤ 3/16) (hrd : 1 < radius r d (3/16))
    (D : Cov) (P : Measure Sm) (v : WeightedKernels)
    (hu : InStepRange n L A A κ c ε d δ η u) :
    let h := activityRadius c d
    let t := referenceRadius L ε
    let F := path L ho ε D P u
    let H := path L ho ε D P (bareR u)
    let Q := second L ho ε D v u
    let J := linearPart L ho ε D P u
    let s := globalFieldNorm n L 0 0 h κ u.R
    let s₀ := globalZeroNorm n L 0 0 t u.R
    let b := ENNReal.ofReal (K*(L:ℝ)^(-(1-ε)/2))
    let R := (concreteStep L ho (scalingDimension ε) D P id v u).R
    (∀ X, IsPoly L 1 X → EntireJet n (fun z => F z X)) →
    (∀ X, IsPoly L 1 X → EntireJet n (fun z => H z X)) →
    (∀ X, IsPoly L 1 X → ∀ φ, Vanish 2 (fun z => H z X φ - z^2 * Q X φ)) →
    (∀ X, IsPoly L 1 X → ∀ φ, Vanish 3 (fun z => F z X φ - H z X φ - z^3 * J X φ)) →
    (∀ z : ℂ,
      (‖z‖ ≤ radius r d (1/4) → globalFieldNorm n L 1 0 h κ (H z) ≤ ENNReal.ofReal B) ∧
      (‖z‖ ≤ radius r d (11/12) → globalZeroNorm n L 1 0 t (H z) ≤ ENNReal.ofReal B) ∧
      (‖z‖ ≤ radius r d (3/16) → globalFieldNorm n L 1 0 h κ (F z) ≤ ENNReal.ofReal B) ∧
      (‖z‖ ≤ radius r d (11/16) → globalZeroNorm n L 1 0 t (F z) ≤ ENNReal.ofReal B)) →
    changes n L h t κ d C Q (finalQ L ho ε D P v u) →
    Smooth n L J → globalFieldNorm n L 1 0 h κ J ≤ b*s →
    globalZeroNorm n L 1 0 t J ≤ b*(s₀ + ENNReal.ofReal (T*d^(9/4:ℝ))*s) →
    ∀ K₀ Cₗ : ℝ, K ≤ K₀ → T ≤ Cₗ → jointPrice r B C K T A ≤ Cₗ →
    globalFieldNorm n L 1 0 h κ R ≤ ENNReal.ofReal (K₀*(L:ℝ)^(-(1-ε)/2))*s +
      ENNReal.ofReal (Cₗ*d^(3/4:ℝ)) ∧
    globalZeroNorm n L 1 0 t R ≤ ENNReal.ofReal (K₀*(L:ℝ)^(-(1-ε)/2))*
      (s₀ + ENNReal.ofReal (Cₗ*d^(9/4:ℝ))*s) + ENNReal.ofReal (Cₗ*d^(11/4:ℝ)) := by
  intro h t F H Q J s s₀ b R hf hg hv hv' hbound hchg hj hj₁ hj₂ K₀ Cₗ hK₀ hCl hCl'
  have hh : 0 < h := mul_pos hc (Real.rpow_pos_of_pos hd.1 _)
  have ht : 0 < t := (reference_bounds ho.pos he).1
  obtain ⟨hQ,hQ',hq,hq',ht₁,ht₂⟩ := hchg
  obtain ⟨h₁,h₂⟩ := rough_bounds hK hT hA ho.pos he.2 hd hη hu hj₁ hj₂
  let W := max C (rough K T A)
  have hw : C ≤ W := le_max_left ..
  have hw' : rough K T A ≤ W := le_max_right ..
  have hp := hd.1
  obtain ⟨h₃,h₄⟩ := combine_defects hs ho.pos hh ht hr hd hrd hb.le hC.le (hC.trans_le hw)
    hf hg hQ hj hQ' hv hv' hbound hq hq'
    (h₁.trans (relax hw' (by positivity))) (h₂.trans (relax hw' (by positivity)))
    (ht₁.trans (relax hw (by positivity))) (ht₂.trans (relax hw (by positivity)))
  have eq : R = F 1 - finalQ L ho ε D P v u := by
    unfold F
    rw [path_one]
    rfl
  rw [eq]
  have hscale : b ≤ ENNReal.ofReal (K₀*(L:ℝ)^(-(1-ε)/2)) := relax hK₀ (by positivity)
  exact ⟨h₃.trans (add_le_add (hj₁.trans (mul_le_mul_of_nonneg_right hscale zero_le))
    (relax hCl' (by positivity))),
    h₄.trans (add_le_add (hj₂.trans (mul_le_mul hscale
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (relax hCl (by positivity)) zero_le))
      zero_le zero_le)) (relax hCl' (by positivity)))⟩

end
end ConformalPhi4.BMS.Order.Interpolation
