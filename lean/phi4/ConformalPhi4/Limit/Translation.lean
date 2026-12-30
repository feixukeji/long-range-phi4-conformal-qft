import ConformalPhi4.Limit.FiniteWard

/-! 任意实平移保持完整基本胞腔上的作用量，因而保持倾斜场的局部矩。 -/
open MeasureTheory ProbabilityTheory Set Filter
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Classical

variable {D : DCutoff} {Δ g μ a : ℝ} {L M q : ℕ} {γ : Measure Sm}

private lemma center (ha : 0 < a) (x : R3) (z : DCutoff.Grid) :
    x - shift a z ∈ cell a ↔ z = fun i => ⌊(x i + a/2)/a⌋ := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  change (- (a/2) ≤ x i - a * (z i:ℝ) ∧ x i - a * (z i:ℝ) < a/2) ↔ _
  rw [eq_comm,Int.floor_eq_iff,le_div_iff₀ ha,div_lt_iff₀ ha]
  constructor <;> intro h <;> constructor <;> linarith

theorem cell_translate (ha : 0 < a) {u : R3 → ℝ} (hu : Continuous u)
    (hp : ∀ x z, u (x + shift a z) = u x) (t : R3) :
    (∫ x in cell a, u (x+t)) = ∫ x in cell a, u x := by
  let A := fun z => cell a ∩ (fun x => x+t-shift a z) ⁻¹' cell a
  let B := fun z => cell a ∩ (fun x => x-t+shift a z) ⁻¹' cell a
  have hA (z) : MeasurableSet (A z) := (cell_meas a).inter
    (((measurable_id.add_const t).sub_const _) (cell_meas a))
  have hB (z) : MeasurableSet (B z) := (cell_meas a).inter
    (((measurable_id.sub_const t).add_const _) (cell_meas a))
  have hneg (z : DCutoff.Grid) : shift a (-z) = -shift a z := by
    ext i
    change a * ((-z i : ℤ):ℝ) = -(a * (z i:ℝ))
    push_cast; ring
  have he (x : R3) (z : DCutoff.Grid) :
      x-t+shift a z ∈ cell a ↔ -z = fun i => ⌊((x-t) i + a/2)/a⌋ := by
    rw [← center ha,hneg,sub_neg_eq_add]
  have h₁ : ⋃ z, A z = cell a := by
    ext x
    simp only [A,mem_iUnion,mem_inter_iff,mem_preimage,center ha]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩
  have h₂ : ⋃ z, B z = cell a := by
    ext x
    simp only [B,mem_iUnion,mem_inter_iff,mem_preimage,he]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨-_,h,neg_neg _⟩⟩
  have dA : Pairwise (Function.onFun Disjoint A) := by
    intro z w h
    exact disjoint_left.mpr fun x hu hv =>
      h (((center ha (x+t) z).mp hu.2).trans ((center ha (x+t) w).mp hv.2).symm)
  have dB : Pairwise (Function.onFun Disjoint B) := by
    intro z w h
    exact disjoint_left.mpr fun x hu hv =>
      h (neg_injective (((he x z).mp hu.2).trans ((he x w).mp hv.2).symm))
  have iA : IntegrableOn (fun x => u (x+t)) (⋃ z, A z) := by
    rw [h₁]; exact cell_integrable (hu.comp (continuous_id.add continuous_const)) _
  have iB : IntegrableOn u (⋃ z, B z) := by rw [h₂]; exact cell_integrable hu _
  conv_lhs => rw [← h₁,integral_iUnion hA dA iA]
  conv_rhs => rw [← h₂,integral_iUnion hB dB iB]
  refine tsum_congr fun z => ?_
  rw [← integral_indicator (hA z),← integral_indicator (hB z)]
  conv_rhs => rw [← integral_add_right_eq_self _ (t-shift a z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hv : u (x+(t-shift a z)) = u (x+t) := by
    rw [← hp _ z,show x + (t-shift a z) + shift a z = x+t by abel]
  have hm : x ∈ A z ↔ x + (t - shift a z) ∈ B z := by
    simp only [A,B,mem_inter_iff,mem_preimage,
      show x+t-shift a z-t+shift a z = x by abel,
      show x+(t-shift a z) = x+t-shift a z by abel]
    exact and_comm
  simp only [indicator,hv]
  exact if_congr hm rfl rfl

def translate (t : E3) : Sm → Sm := shf (-t)

lemma translate_apply (t : E3) (φ : Sm) (y : E3) :
    (translate t φ : E3 → ℝ) y = (φ : E3 → ℝ) (y+t) := by rw [translate,shf_apply,sub_neg_eq_add]

lemma translate_meas (t : E3) : Measurable (translate t) := by
  apply meas_iff.mpr
  intro x
  simp only [translate_apply]
  exact ev_meas_at _

theorem V_translate (D : DCutoff) (Δ g μ : ℝ) (ha : 0 < a) {φ : Sm}
    (hp : φ ∈ periodicSet a) (t : E3) :
    D.V Δ g μ a (translate t φ) = D.V Δ g μ a φ := by
  have e (x) : eval (translate t φ) x = eval φ (x+euclid t) :=
    translate_apply t φ (WithLp.ofLp x)
  simp only [DCutoff.V,e]
  exact cell_translate ha (density_cont g μ (D.P Δ 0 1 0) φ)
    (fun x z => by simp [density,hp x z]) (euclid t)

theorem gaussian_translate (law : D.Gaussian Δ L M q γ) (t : E3) :
    γ.map (translate t) = γ := by
  have := law.1
  have hm := translate_meas t
  have := Measure.isProbabilityMeasure_map (μ := γ) hm.aemeasurable
  have h := law.2.1.comp_right euclid
  have hh : IsGaussianProcess (fun x (φ : Sm) => (φ : E3 → ℝ) x) (γ.map (translate t)) := by
    refine ⟨fun I => ⟨?_⟩⟩
    have hI : Measurable (fun φ : Sm => I.restrict (fun x => (φ : E3 → ℝ) x)) :=
      measurable_pi_lambda _ fun i => ev_meas_at _
    rw [Measure.map_map hI hm]
    simp only [Function.comp_def,translate_apply]
    exact ((h.comp_right (fun x => x+t)).hasGaussianLaw I).isGaussian_map
  refine BMS.centeredGaussianSm_ext hh h (fun x => ?_)
    (fun x => law.2.2.1 (euclid x)) (fun x y => ?_)
  · rw [integral_map hm.aemeasurable (ev_meas_at x).aestronglyMeasurable]
    simp only [translate_apply]
    exact law.2.2.1 (euclid _)
  · have hxy : Measurable (fun φ : Sm => (φ : E3 → ℝ) x * (φ : E3 → ℝ) y) :=
      (ev_meas_at x).mul (ev_meas_at y)
    rw [integral_map hm.aemeasurable hxy.aestronglyMeasurable]
    simp only [translate_apply]
    refine (law.2.2.2.1 (euclid (x+t)) (euclid (y+t))).trans ?_
    rw [map_add,map_add,add_sub_add_right_eq_sub]
    exact (law.2.2.2.1 (euclid x) (euclid y)).symm

theorem stationary_product (hL : 1 ≤ L) (law : D.Gaussian Δ L M q γ)
    (g μ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) (x : E3) :
    let W := fun φ => Real.exp (-D.V Δ g μ (side L M q) φ)
    (∫ φ, W φ * u ((φ : E3 → ℝ) x) ∂γ) = ∫ φ, W φ * u ((φ : E3 → ℝ) 0) ∂γ := by
  intro W
  have hm : Measurable (fun φ : Sm => W φ * u ((φ : E3 → ℝ) 0)) :=
    (D.measurable_V ..).neg.exp.mul (hu.comp (ev_meas_at 0))
  conv_rhs => rw [← gaussian_translate law x,integral_map (translate_meas x).aemeasurable
    hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [law.2.2.2.2] with φ hφ
  simp only [W,V_translate D _ _ _ (side_positive hL M q) hφ,translate_apply,zero_add]

end
end ConformalPhi4.Limit
