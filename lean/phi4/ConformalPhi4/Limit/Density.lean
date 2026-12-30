import ConformalPhi4.Limit.Spread

/-! 空间积分与带源期望的交换。二点项的绝对值由两端的平方控制。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (UM BC v1 v2 NN)
variable {Q : Measure Sm} [IsProbabilityMeasure Q] {w : Sm → ℝ}

lemma avg_single (hw : UM Q (fun φ _ => w φ)) {F : Sm → E3 → ℝ} (hf : UM Q F)
    {s : E3 → ℝ} (hs : BC s) :
    avg Q w (fun φ => ∫ x, s x * F φ x) = ∫ x, s x * avg Q w (fun φ => F φ x) := by
  have he (φ) : w φ * (∫ x, s x * F φ x) = ∫ x, s x * (w φ * F φ x) := by
    rw [← integral_const_mul]; simp only [mul_left_comm (w φ) (s _)]
  simp only [avg,he,(hw.mul hf).swap hs,← mul_div_assoc,integral_div]

lemma um_transport {C : Sm} (h : Ward1.GF Q id C) (Δ g μ c : ℝ) :
    UM Q (fun φ x => NN Δ g μ c ((φ : E3 → ℝ) x)) := by
  let a := (4*Δ-3)*g
  let b := (2*Δ-3)*μ
  refine (((h.um.pow 4).const_mul a).add (((h.um.pow 2).const_mul (b-6*c*a)).add
    (UM.const (3*c^2*a-c*b)))).congr fun φ x => ?_
  simp only [NN,id_eq,a,b]; ring

lemma avg_spatial {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {F : E → Sm → ℝ} (hf : Measurable (Function.uncurry F)) (hw : Measurable w)
    {K : E → ℝ} (hm : Measurable K) (hi : Integrable K μ)
    (hint : ∀ x, Integrable (fun φ => w φ * F x φ) Q)
    {B : ℝ} (hb : ∀ x, (∫ φ, ‖w φ * F x φ‖ ∂Q) ≤ B) :
    avg Q w (fun φ => ∫ x, K x * F x φ ∂μ) = ∫ x, K x * avg Q w (F x) ∂μ := by
  let H := fun x φ => K x * (w φ * F x φ)
  have hH : Measurable (Function.uncurry H) :=
    (hm.comp measurable_fst).mul ((hw.comp measurable_snd).mul hf)
  have h : Integrable (Function.uncurry H) (μ.prod Q) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (hint x).const_mul (K x)),?_⟩
    refine (hi.norm.mul_const B).mono' hH.aestronglyMeasurable.norm.integral_prod_right'
      (ae_of_all _ fun x => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [H,norm_mul (K x),integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  have e (φ) : w φ * (∫ x, K x * F x φ ∂μ) = ∫ x, H x φ ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm ..)
  simp only [avg,e,← integral_integral_swap h,H,integral_const_mul,← mul_div_assoc,integral_div]

variable {γ : ℕ → Measure Sm} {W : ℕ → Sm → ℝ} {g μ c : ℝ} {K : E3 → E3 → ℝ}

def pairPoly (g μ c : ℝ) (t s : ℝ) := v1 g μ c t * v1 g μ c s

lemma pair_cont (g μ c : ℝ) : Continuous (Function.uncurry (pairPoly g μ c)) :=
  ((Ward1.v1_cont g μ c).comp continuous_fst).mul ((Ward1.v1_cont g μ c).comp continuous_snd)

lemma pairV_eq (g μ c : ℝ) (hK : Continuous (Function.uncurry K))
    (hc : HasCompactSupport (Function.uncurry K)) (φ : Sm) :
    pairV g μ c 1 K φ = ∫ p : E3 × E3, K p.1 p.2 * atPair (pairPoly g μ c) p.1 p.2 φ := by
  let v := fun x => v1 g μ c ((φ : E3 → ℝ) x)
  have hv : Continuous v := (Ward1.v1_cont ..).comp (sm_cont φ)
  have hi : Integrable (fun p : E3 × E3 => K p.1 p.2 * (v p.1 * v p.2))
      (volume.prod volume) :=
    (hK.mul ((hv.comp continuous_fst).mul (hv.comp continuous_snd))).integrable_of_hasCompactSupport
      hc.mul_right
  change _ = ∫ p : E3 × E3, K p.1 p.2 * (v p.1 * v p.2) ∂volume.prod volume
  rw [integral_prod _ hi]
  simp only [pairV,Pi.one_apply,one_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x =>
    integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only [v]; ring

set_option maxHeartbeats 900000 in
lemma pair_avg [∀ q, IsProbabilityMeasure (γ q)] (h : PairLimit γ W (pairPoly g μ c))
    (q : ℕ) (hw : Measurable (W q)) (hp : ∀ φ, 0 < W q φ)
    (hz : 0 < ∫ φ, W q φ ∂γ q) (hK : Continuous (Function.uncurry K))
    (hc : HasCompactSupport (Function.uncurry K)) :
    avg (γ q) (W q) (pairV g μ c 1 K) =
      ∫ p : E3 × E3, K p.1 p.2 * sample γ W (atPair (pairPoly g μ c) p.1 p.2) q := by
  let F := fun p : E3 × E3 => atPair (pairPoly g μ c) p.1 p.2
  have hm1 : Measurable fun p : (E3 × E3) × Sm => (p.2 : E3 → ℝ) p.1.1 :=
    joint_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hm2 : Measurable fun p : (E3 × E3) × Sm => (p.2 : E3 → ℝ) p.1.2 :=
    joint_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hm : Measurable (Function.uncurry F) := ((Ward1.v1_cont g μ c).measurable.comp hm1).mul
    ((Ward1.v1_cont g μ c).measurable.comp hm2)
  obtain ⟨B,hB⟩ := h.2.1
  let A := B * ∫ φ, W q φ ∂γ q
  have hh (x y) : (∫ φ, W q φ * atPair (pairPoly g μ c) x y φ ∂γ q) ≤ A := (div_le_iff₀ hz).mp ((le_abs_self _).trans (hB q x y))
  rw [funext (pairV_eq g μ c hK hc)]
  refine avg_spatial (μ := volume) (F := F) hm hw hK.measurable
    (hK.integrable_of_hasCompactSupport hc) (fun p => h.1 q p.1 p.2) (B := A+A) ?_
  rintro ⟨x,y⟩
  refine (integral_mono ((h.1 q x y).norm) ((h.1 q x x).add (h.1 q y y)) ?_).trans ?_
  · intro φ
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (hp φ),Pi.add_apply,atPair,pairPoly,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp φ).le
    nlinarith [sq_nonneg (|v1 g μ c ((φ : E3 → ℝ) x)| - |v1 g μ c ((φ : E3 → ℝ) y)|),
      sq_abs (v1 g μ c ((φ : E3 → ℝ) x)),sq_abs (v1 g μ c ((φ : E3 → ℝ) y))]
  rw [integral_add' (h.1 q x x) (h.1 q y y)]
  exact add_le_add (hh x x) (hh y y)

end
end ConformalPhi4.Limit
