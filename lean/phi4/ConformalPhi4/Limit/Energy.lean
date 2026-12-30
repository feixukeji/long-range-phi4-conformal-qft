import ConformalPhi4.Limit.Translation

/-! 去体积的紧性。固定紫外尺度时利用能量控制点值。
按平移不变性约去胞腔体积，归一化时无需配分函数的一致下界。 -/
open MeasureTheory ProbabilityTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (v0 UM)

variable {D : DCutoff} {Δ g μ a : ℝ} {L M q : ℕ} {γ : Measure Sm}

lemma energy_tilt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ℝ} (hi : Integrable V P) (he : Integrable (fun x => Real.exp (-V x)) P)
    (hp : Integrable (fun x => Real.exp (-V x) * V x) P) :
    (∫ x, Real.exp (-V x) * V x ∂P) ≤ (∫ x, Real.exp (-V x) ∂P) * ∫ x, V x ∂P := by
  let m := ∫ x, V x ∂P
  have h (x) : Real.exp (-V x) * V x - Real.exp (-V x) * m ≤ Real.exp (-m) * (V x - m) := by
    rw [← mul_sub]
    rcases le_total (V x) m with h|h
    · exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (neg_le_neg h)) (sub_nonpos.mpr h)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h)) (sub_nonneg.mpr h)
  have hu := integral_mono (hp.sub (he.mul_const m))
    ((hi.sub (integrable_const m)).const_mul (Real.exp (-m))) h
  simp only [Pi.sub_apply,integral_sub hp (he.mul_const m),integral_mul_const,
    integral_const_mul,integral_sub hi (integrable_const m),integral_const,
    probReal_univ,one_smul] at hu
  change (∫ x, Real.exp (-V x) * V x ∂P) - (∫ x, Real.exp (-V x) ∂P) * m ≤
    Real.exp (-m) * (m-m) at hu
  simpa only [sub_self,mul_zero,sub_nonpos] using hu

lemma cellWeight_pos (ha : 0 < a) : 0 < ∫ x, cellWeight a x := by
  rw [integral_pos_iff_support_of_nonneg (cellWeight_nonneg _) (cellWeight_bc ha).integrable]
  have hp := (Metric.isOpen_ball (x := (0:E3)) (ε := a/2)).measure_pos volume
    ⟨0,Metric.mem_ball_self (by positivity)⟩
  refine hp.trans_le (measure_mono fun x hx => ?_)
  rw [Metric.mem_ball,dist_zero_right] at hx
  have h : euclid x ∈ cell a := fun i => by
    have hi : |x i| < a/2 := (norm_le_pi_norm x i).trans_lt hx
    exact ⟨(abs_lt.mp hi).1.le,(abs_lt.mp hi).2⟩
  change cellWeight a x ≠ 0
  rw [cellWeight,if_pos h]; norm_num

def bareMean (g μ c p : ℝ) :=
  ∫ t, v0 g μ c t ∂gaussianReal 0 p.toNNReal

theorem gaussian_point (hL : 1 ≤ L) (law : D.Gaussian Δ L M q γ)
    (g μ c : ℝ) (x : E3) :
    (∫ φ, v0 g μ c ((φ : E3 → ℝ) x) ∂γ) =
      bareMean g μ c (D.P Δ ((L:ℝ)^M)⁻¹ 1 0) := by
  have := law.1
  let Y := fun φ : Sm => (φ : E3 → ℝ) x
  have hg : HasGaussianLaw Y γ := law.2.1.hasGaussianLaw_eval (euclid x)
  have hz : ∫ φ, Y φ ∂γ = 0 := law.2.2.1 (euclid x)
  have hv : Var[Y;γ] = D.P Δ ((L:ℝ)^M)⁻¹ 1 0 := by
    rw [variance_eq_integral hg.aemeasurable,hz]
    simp only [sub_zero,Y]
    exact diagonal hL law x
  have he := hg.map_eq_gaussianReal
  rw [hz,hv] at he
  rw [bareMean,← he,integral_map hg.aemeasurable (Ward1.v0_cont ..).aestronglyMeasurable]

def weight (D : DCutoff) (Δ g μ a : ℝ) (φ : Sm) := Real.exp (-D.V Δ g μ a φ)

theorem energy_point (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (law : D.Gaussian Δ L M q γ)
    (hg : 0 < g) (μ : ℝ) (x : E3) :
    let c := D.P Δ 0 1 0
    let p := D.P Δ ((L:ℝ)^M)⁻¹ 1 0
    let W := weight D Δ g μ (side L M q)
    (∫ φ, W φ * v0 g μ c ((φ : E3 → ℝ) x) ∂γ) ≤ (∫ φ, W φ ∂γ) * bareMean g μ c p := by
  intro c p W
  have := law.1
  obtain ⟨C,_,h⟩ := gaussian_GF hL hd law
  let a := side L M q
  have ha := side_positive hL M q
  let χ := cellWeight a
  let V := D.V Δ g μ a
  let F := fun (φ : Sm) (y : E3) => v0 g μ c ((φ : E3 → ℝ) y)
  have hF : UM γ F := Ward1.um_v0 h
  have hχ : Ward1.BC χ := cellWeight_bc ha
  have hW : UM γ (fun φ _ => W φ) := by
    have hu := Ward1.um_G (μ := μ) (c := c) h (located_zero ∅).1 hχ (cellWeight_nonneg a) hg
    refine hu.congr fun φ _ => ?_
    simp only [id_eq,χ,c,Gf_cell,gibbs,BMS.FluctuationLaw.smearSource,Pi.zero_apply,zero_mul,
      integral_zero,add_zero]
    rfl
  have hV (φ) : (∫ y, χ y * F φ y) = V φ := Vf_cell D Δ g μ a φ
  have hWV (φ) : (∫ y, χ y * (W φ * F φ y)) = W φ * V φ := by
    rw [← hV,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm ..)
  have hi := hF.int_int hχ
  have hi' := (hW.mul hF).int_int hχ
  have he := hF.swap hχ
  have he' := (hW.mul hF).swap hχ
  have hy (y) : (∫ φ, W φ * F φ y ∂γ) = (∫ φ, W φ * F φ 0 ∂γ) :=
    stationary_product hL law g μ (Ward1.v0_cont ..).measurable y
  have hu (y) : (∫ φ, F φ y ∂γ) = bareMean g μ c p := gaussian_point hL law g μ c y
  simp only [hV,hWV,hy,hu,integral_mul_const] at hi hi' he he'
  have hv := energy_tilt hi (hW.integrable 0) hi'
  change (∫ φ, W φ * V φ ∂γ) ≤ (∫ φ, W φ ∂γ) * ∫ φ, V φ ∂γ at hv
  rw [he',he,mul_left_comm (∫ φ, W φ ∂γ)] at hv
  change (∫ φ, W φ * F φ x ∂γ) ≤ _
  rw [hy]
  exact le_of_mul_le_mul_left hv (cellWeight_pos ha)

theorem tilted_point (D : DCutoff) (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (M : ℕ)
    (hg : 0 < g) (μ : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ q : ℕ, ∀ γ, D.Gaussian Δ L M q γ → ∀ x : E3,
      let Q := γ.tilted (fun φ => -D.V Δ g μ (side L M q) φ)
      Integrable (fun φ : Sm => |(φ : E3 → ℝ) x|) Q ∧ (∫ φ, |(φ : E3 → ℝ) x| ∂Q) ≤ B := by
  let c := D.P Δ 0 1 0
  let p := D.P Δ ((L:ℝ)^M)⁻¹ 1 0
  obtain ⟨A,hA⟩ := Ward1.v0_below hg (μ-1) c
  let B := A+c+1
  have hb (t : ℝ) : |t| ≤ v0 g μ c t + B := by
    have h := hA t
    unfold B
    unfold v0 at h ⊢
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t+1)]
  refine ⟨max 0 (bareMean g μ c p+B),le_max_left ..,fun q γ law x => ?_⟩
  have := law.1
  intro Q
  let W := weight D Δ g μ (side L M q)
  have hi : Integrable W γ := D.integrable_density hg Δ μ _
  have hz : 0 < ∫ φ, W φ ∂γ := integral_exp_pos hi
  obtain ⟨C,_,h⟩ := gaussian_GF hL hd law
  have hW : UM γ (fun φ _ => W φ) := by
    have hu := Ward1.um_G (μ := μ) (c := c) h (located_zero ∅).1
      (cellWeight_bc (side_positive hL M q)) (cellWeight_nonneg _) hg
    refine hu.congr fun φ _ => ?_
    simp only [id_eq,c,Gf_cell,gibbs,BMS.FluctuationLaw.smearSource,Pi.zero_apply,zero_mul,
      integral_zero,add_zero]
    rfl
  let Y := fun φ : Sm => (φ : E3 → ℝ) x
  have hy : Integrable (fun φ => W φ * |Y φ|) γ := by
    have hh := ((hW.mul h.um).integrable x).abs
    simpa only [abs_mul,show ∀ φ, |W φ| = W φ from fun _ => abs_of_pos (Real.exp_pos _),id_eq,Y] using hh
  constructor
  · exact (integrable_tilted_iff hi _).mpr hy
  unfold Q
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,integral_div]
  refine le_trans ?_ (le_max_right _ _)
  apply (div_le_iff₀ hz).mpr
  have hu : Integrable (fun φ => W φ * v0 g μ c (Y φ)) γ :=
    (hW.mul (Ward1.um_v0 h)).integrable x
  refine (integral_mono hy (hu.add (hi.mul_const B)) (fun φ => ?_)).trans ?_
  · exact (mul_le_mul_of_nonneg_left (hb (Y φ)) (Real.exp_pos _).le).trans_eq (mul_add ..)
  simp only [Pi.add_apply]
  rw [integral_add hu (hi.mul_const B),integral_mul_const,mul_comm (_+_),mul_add _ (bareMean g μ c p) B]
  exact add_le_add (energy_point hL hd law hg μ x) le_rfl

end
end ConformalPhi4.Limit
