import ConformalQFT.SpinUniquenessQuartic

/-! The local double-spin moment tensor is nonnegative against every
test which is nonnegative on even partitions of its ports. -/

namespace ConformalQFT.Lattice.Uniqueness.Tangle
open MeasureTheory Set Filter Topology
open private Griffiths.preserves from ConformalQFT.GriffithsSigns
noncomputable section
set_option maxHeartbeats 1400000
variable {R ι : Type} [Ring R] [Fintype R] [Fintype ι] {a g : ℝ}

def density (a g : ℝ) (v : Plane) :=
  Real.exp (-2*a * radiusSq v - 6*g * radiusSq v ^ 2 + 4*g * quartic v)

lemma density_cont (a g : ℝ) : Continuous (density a g) := by
  unfold density quartic radiusSq
  fun_prop

lemma density_bound (a : ℝ) (hg : 0 < g) (v : Plane) (n : ℕ) :
    density a g v * Real.exp (n * radiusSq v) ≤
      Real.exp (((n:ℝ)+1-2*a)^2 / (8*g)) * Real.exp (-radiusSq v) := by
  have he : quartic v ≤ radiusSq v ^ 2 := by
    rw [quartic_eq,radiusSq]
    nlinarith [mul_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))]
  have hl : ((n:ℝ)+1-2*a) * radiusSq v - 2*g * radiusSq v^2 ≤
      ((n:ℝ)+1-2*a)^2 / (8*g) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (4*g*radiusSq v - ((n:ℝ)+1-2*a))]
  rw [density,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hl,mul_le_mul_of_nonneg_left he hg.le]

lemma gaussian_integrable : Integrable (fun v : Plane => Real.exp (-radiusSq v)) := by
  have hi : Integrable (fun v : Plane => ∏ i, Real.exp (-1 * (v i)^2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ (y : ℝ) => Real.exp (-1 * y^2))
      fun _ => integrable_exp_neg_mul_sq one_pos
  have he : (Finset.univ : Finset Bit) = {0,1} := by decide
  simpa [he,radiusSq,← Real.exp_add,neg_add,add_comm] using hi

lemma port_int (a : ℝ) (hg : 0 < g) (b : ι → Bit) :
    Integrable (fun v => density a g v * ∏ i, v (b i)) := by
  let n := Fintype.card ι
  refine (gaussian_integrable.const_mul (Real.exp (((n:ℝ)+1-2*a)^2 / (8*g)))).mono'
    ((density_cont _ _).mul (continuous_finsetProd _ fun _ _ =>
      continuous_apply _)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [norm_mul,norm_prod,Real.norm_of_nonneg (show 0 ≤ density a g v from (Real.exp_pos _).le)]
  refine le_trans ?_ (density_bound a hg v n)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Real.exp_nat_mul,show Real.exp (radiusSq v) ^ n = ∏ _ : ι, Real.exp (radiusSq v) by
    simp [n]]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  have hs : v (b i) ^ 2 ≤ radiusSq v := by
    rcases bit_cases (b i) with h|h <;> rw [h,radiusSq] <;> nlinarith
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (Real.add_one_le_exp _)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v (b i) + 1)], by nlinarith [sq_nonneg (v (b i) - 1)]⟩

def vertex (a g : ℝ) (b : ι → Bit) := ∫ v, density a g v * ∏ i, v (b i)

lemma angular_identity {F : Plane → ℝ} (hf : Continuous F) (hi : Integrable F) :
    Integrable (fun v => ∫ t in (0:ℝ)..(2*Real.pi), F (turn t v)) ∧
    (∫ v, ∫ t in (0:ℝ)..(2*Real.pi), F (turn t v)) = 2*Real.pi * ∫ v, F v := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let U (t : ℝ) (v : Plane) := F (turn t v)
  have hm (t : ℝ) : MeasurePreserving (turn t) volume volume :=
    Griffiths.preserves _ (turn_twice t)
  have he (t : ℝ) : MeasurableEmbedding (turn t) :=
    (show Plane ≃ᵐ Plane from ⟨(turn_twice t).toPerm _, (hm t).measurable,
      (hm t).measurable⟩).measurableEmbedding
  have hc : Continuous (Function.uncurry U) := by
    refine hf.comp (show Continuous (fun p : ℝ × Plane => turn p.1 p.2) from
      continuous_pi fun i => ?_)
    rcases bit_cases i with rfl|rfl <;> simp only [turn_zero,turn_one] <;> fun_prop
  have hj : Integrable (Function.uncurry U) (μ.prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun t => ((hm t).integrable_comp_emb (he t)).mpr hi, ?_⟩
    refine (integrable_const (μ := μ) (∫ v, ‖F v‖)).congr (ae_of_all _ fun t => ?_)
    exact ((hm t).integral_comp (he t) (fun v => ‖F v‖)).symm
  have hpi := mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos
  simp_rw [intervalIntegral.integral_of_le hpi.le]
  refine ⟨hj.integral_prod_right,?_⟩
  change (∫ v, ∫ t, U t v ∂μ) = _
  rw [← integral_integral_swap hj]
  have hu (t : ℝ) : (∫ v, U t v) = ∫ v, F v := (hm t).integral_comp (he t) F
  simp_rw [hu]
  simp [μ, Real.volume_real_Ioc,smul_eq_mul,Real.pi_pos.le]

lemma angular_average {F : Plane → ℝ} (hf : Continuous F) (hi : Integrable F)
    (hp : ∀ v, 0 ≤ ∫ t in (0:ℝ)..(2*Real.pi), F (turn t v)) :
    0 ≤ ∫ v, F v := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*Real.pi by positivity)
  rw [← (angular_identity hf hi).2]
  exact integral_nonneg hp

theorem vertex_nonneg (a : ℝ) (hg : 0 < g) (c : ι → R →+* Bit) (f : R → ℝ)
    (h : Tests ⊤ Finset.univ c f) :
    0 ≤ ∑ r, f r * vertex a g (fun i => c i r) := by
  classical
  let F (v : Plane) := density a g v * ports c f v
  have he (v : Plane) : F v = ∑ r, f r * (density a g v * ∏ i, v (c i r)) := by
    unfold F ports
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hi (r : R) := (port_int a hg (fun i => c i r)).const_mul (f r)
  have hF : Integrable F := by
    rw [funext he]
    exact integrable_finsetSum _ fun r _ => hi r
  have he' : (∫ v, F v) = ∑ r, f r * vertex a g (fun i => c i r) := by
    simp_rw [he]
    rw [integral_finsetSum _ fun r _ => hi r]
    simp only [integral_const_mul,vertex]
  rw [← he']
  refine angular_average ((density_cont _ _).mul (ports_cont c f)) hF fun v => ?_
  let d := Real.exp (-2*a * radiusSq v - 6*g * radiusSq v ^ 2)
  have hh (t : ℝ) : F (turn t v) =
      d * (ports c f (turn t v) * Real.exp (4*g * quartic (turn t v))) := by
    unfold F density d
    rw [turn_radius,Real.exp_add]
    ring
  change 0 ≤ ∫ t in (0:ℝ)..(2 * Real.pi), F (turn t v)
  simp_rw [hh,intervalIntegral.integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le (angular_exp c f h v (by positivity))

end
end ConformalQFT.Lattice.Uniqueness.Tangle
