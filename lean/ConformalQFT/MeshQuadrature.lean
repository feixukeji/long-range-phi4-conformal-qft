import ConformalQFT.MeshRiemann

/-! Quantitative quadrature on the unit support ball, allowing a uniform
error in the sampled values. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Filter Topology

open private Coords corner corner_measurable corner_dist integral_step from ConformalQFT.MeshRiemann

private lemma coord_norm_le (y : R3) : ‖y.ofLp‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => PiLp.norm_apply_le y i

private lemma corner_error {H : ℕ} (hH : 0 < H) (x : Coords) :
    ‖point H (corner H x) - WithLp.toLp 2 x‖ ≤ 2 * (H:ℝ)⁻¹ := by
  have hd := corner_dist hH x
  rw [dist_eq_norm] at hd
  have hi (i : Fin 3) :
      ‖(point H (corner H x) - WithLp.toLp 2 x) i‖^2 ≤ ((H:ℝ)⁻¹)^2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm ((point H (corner H x)).ofLp - x) i).trans hd) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- Outside the cube of radius two, both the point and its lower corner
are outside the open Euclidean unit ball, even for `H = 1`. -/
private lemma outside_cube {H : ℕ} (hH : 0 < H) (x : Coords)
    (hx : x ∉ Metric.closedBall (0 : Coords) 2) :
    1 ≤ ‖WithLp.toLp 2 x‖ ∧ 1 ≤ ‖point H (corner H x)‖ := by
  have h : 2 < ‖x‖ := lt_of_not_ge fun he => hx (mem_closedBall_zero_iff.mpr he)
  have hd := (corner_dist hH x).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ H from hH)))
  have ht := dist_triangle (0 : Coords) (point H (corner H x)).ofLp x
  rw [dist_zero_left, dist_zero_left] at ht
  constructor
  · exact (show 1 ≤ ‖x‖ by linarith).trans (coord_norm_le (WithLp.toLp 2 x))
  · exact le_trans (by linarith) (coord_norm_le (point H (corner H x)))

/-- The quadrature error is bounded by the mesh spacing times the
Lipschitz constant plus the sampling error, up to an absolute constant. -/
theorem quadrature : ∃ C > (0:ℝ), ∀ H : ℕ, 0 < H → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ f : R3 → ℝ, ∀ g : Site → ℝ,
    (∀ x, 1 ≤ ‖x‖ → f x = 0) → (∀ z, 1 ≤ ‖point H z‖ → g z = 0) →
    (∀ x y, |f x - f y| ≤ A * ‖x-y‖) → (∀ z, |g z - f (point H z)| ≤ B) →
    |(∑' z, g z) / (H:ℝ)^3 - ∫ x, f x| ≤ C * (A * (H:ℝ)⁻¹ + B) := by
  refine ⟨128, by norm_num, ?_⟩
  intro H hH A B hA hB f g hf hg hl he
  let F : Coords → ℝ := fun x => f (WithLp.toLp 2 x)
  let G : Coords → ℝ := fun x => g (corner H x)
  let D := Metric.closedBall (0 : Coords) 2
  let M := B + A * (2 * (H:ℝ)⁻¹)
  have hLip : LipschitzWith ⟨A,hA⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact hl x y
  have hcomp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 1) fun x hx => hf x ?_
    exact le_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
  have hF : Integrable F := (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable
    (hLip.continuous.integrable_of_hasCompactSupport hcomp)
  have hGm : AEStronglyMeasurable G MeasureTheory.volume :=
    ((measurable_of_countable g).comp (corner_measurable H)).aestronglyMeasurable
  have hi : Integrable (D.indicator (fun _ => M)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hb (x : Coords) : ‖G x - F x‖ ≤ D.indicator (fun _ => M) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      exact (abs_sub_le _ (f (point H (corner H x))) _).trans
        (add_le_add (he _) ((hl _ _).trans (mul_le_mul_of_nonneg_left (corner_error hH x) hA)))
    obtain ⟨h₁,h₂⟩ := outside_cube hH x hx
    rw [indicator_of_notMem hx, show G x = 0 from hg _ h₂, show F x = 0 from hf _ h₁,
      sub_zero, norm_zero]
  have hdiff : Integrable (G - F) := hi.mono' (hGm.sub hF.aestronglyMeasurable) (ae_of_all _ hb)
  have hG : Integrable G := by simpa only [sub_add_cancel] using hdiff.add hF
  rw [← integral_step hH g hG, ← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 Coords).measurableEmbedding f, ← integral_sub hG hF, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ hb)).trans ?_
  have hv : MeasureTheory.volume.real D = 64 := by
    rw [measureReal_def, Real.volume_pi_closedBall _ (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, hv]
  unfold M
  linarith

end ConformalQFT.Lattice.Mesh
