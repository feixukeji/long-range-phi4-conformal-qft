import ConformalPhi4.Limit.Upper

/-! §6.1 红外核的局部分解。由于 u 是自卷积，反射 z ↦ x+y−z
可把仿射权的两点平均移到卷积中心。只需同一方向的二阶导数。 -/
open MeasureTheory Filter Topology Finset
open scoped RealInnerProductSpace
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling Volume Classical

variable (D : DCutoff)

def rootRegion (z : R3) := (box (nearest z) 1).image (Volume.block 0)
def rootSm (z : R3) := shf (WithLp.ofLp z) D.bump
def rootNorm := 1 + ∑ a ∈ mi 2, CD.supAbs (pw (wd a) D.bump)
def rootDir (z : R3) : Sm := (rootNorm D)⁻¹ • rootSm D z

lemma root_layer (z : R3) : Layer (rootRegion z) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  rfl

lemma root_card (z : R3) : (rootRegion z).card ≤ 27 := by
  refine card_image_le.trans ?_
  rw [card_box]; norm_num

lemma rootSm_eval (z : R3) (x : E3) :
    (rootSm D z : E3 → ℝ) x = D.g (euclid x - z) := rfl

lemma rootNorm_pos : 0 < rootNorm D :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ =>
    CD.supAbs_nonneg (pw_cpt D.bump_compact _))

lemma rootSm_bound (z : R3) (x : Blk) :
    C2 x.pos (rootSm D z) ≤ rootNorm D := by
  refine C2_le _ (rootNorm_pos D).le (fun a ha y _ => ?_)
  rw [pa_wd,rootSm,pw_shf,shf_apply]
  exact (CD.le_supAbs (pw_cpt D.bump_compact (wd a)) _).trans
    ((single_le_sum (f := fun a => CD.supAbs (pw (wd a) D.bump))
      (fun _ _ => CD.supAbs_nonneg (pw_cpt D.bump_compact _)) (mem_mi.mpr ha)).trans
        (le_add_of_nonneg_left zero_le_one))

lemma rootSm_off (z : R3) (x : Blk) (hx : x.lev = 0) (hn : x ∉ rootRegion z) :
    C2 x.pos (rootSm D z) ≤ 0 := by
  have hm (y : E3) (hy : y ∈ cube x.pos) : 1/2 < ‖euclid y - z‖ := by
    by_contra! h
    have he : x = Volume.block 0 x.pos := by cases x; simp_all only [Volume.block]
    apply hn
    rw [he]
    refine mem_image_of_mem _ (mem_box.mpr fun i => ?_)
    have hi : |y i - z i| ≤ 1/2 := (PiLp.norm_apply_le (euclid y - z) i).trans h
    have hb : |(x.pos i:ℝ) - nearest z i| ≤ 3/2 := by
      have h1 := abs_le.mp (mem_cube.mp hy i)
      have h2 := abs_le.mp (nearest_bound z i)
      have h3 := abs_le.mp hi
      rw [abs_le]; constructor <;> linarith
    have ht : 2 * |x.pos i - nearest z i| ≤ (3:ℤ) := by
      exact_mod_cast (by linarith : 2 * |(x.pos i:ℝ) - nearest z i| ≤ (3:ℝ))
    omega
  refine C2_le _ le_rfl (fun a _ y hy => ?_)
  have ho : IsOpen {y : E3 | 1/2 < ‖euclid y - z‖} :=
    isOpen_lt continuous_const (euclid.continuous.sub continuous_const).norm
  rw [pa_loc ho a (φ := rootSm D z) (fun _ h => D.support _ h) y (hm y hy),abs_zero]

theorem root_direction (z : R3) : Direction (rootRegion z) (rootDir D z) := by
  intro x hx
  have hp := rootNorm_pos D
  rw [rootDir,map_smul_eq_mul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp]
  split
  · rw [mul_one]; exact rootSm_bound D z x
  · rw [mul_zero]; exact rootSm_off D z x hx (by assumption)

lemma root_product (x y : R3) :
    (∫ z, D.g (x-z) * D.g (y-z)) = D.u (x-y) := by
  rw [DCutoff.u,← integral_sub_left_eq_self (fun z => D.g (x-z) * D.g (y-z)) volume x]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [sub_sub_cancel,show y - (x-z) = -(x-y-z) by abel,D.even_g]

lemma root_integrable (α : ℝ) (b x y : R3) :
    Integrable (fun z => coeff α b z * (D.g (x-z) * D.g (y-z))) := by
  have hg : HasCompactSupport D.g := HasCompactSupport.intro (isCompact_closedBall 0 (1/2))
    fun z hz => D.support z (by rwa [Metric.mem_closedBall,dist_zero_right,not_le] at hz)
  have hc (x : R3) : Continuous (fun z => D.g (x-z)) :=
    D.smooth.continuous.comp (continuous_const.sub continuous_id)
  exact ((show Continuous (coeff α b) by unfold coeff; fun_prop).mul ((hc x).mul (hc y)))
    |>.integrable_of_hasCompactSupport
      (hg.comp_homeomorph (Homeomorph.subLeft x)).mul_right.mul_left

theorem root_kernel (α : ℝ) (b x y : R3) :
    (coeff α b x + coeff α b y)/2 * D.u (x-y) =
      ∫ z, coeff α b z * (D.g (x-z) * D.g (y-z)) := by
  let F := fun z => coeff α b z * (D.g (x-z) * D.g (y-z))
  have hi : Integrable F := root_integrable D α b x y
  have he : (∫ z, F (x+y-z)) = ∫ z, F z := integral_sub_left_eq_self F volume _
  have ht : (∫ z, F z) + (∫ z, F z) = (coeff α b x + coeff α b y) * D.u (x-y) := by
    conv_lhs => rhs; rw [← he]
    rw [← integral_add hi (hi.comp_sub_left (x+y)),← root_product,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [F]
    rw [show x-(x+y-z) = -(y-z) by abel,show y-(x+y-z) = -(x-z) by abel,D.even_g,D.even_g]
    unfold coeff
    rw [inner_sub_right,inner_add_right]
    ring
  change _ = ∫ z, F z
  linarith

theorem root_expansion (α l : ℝ) (b : R3) (x y : E3) :
    (coeff α b (l • euclid x) + coeff α b (l • euclid y))/2 * D.u (euclid (x-y)) =
    ∫ z, (rootNorm D)^2 * coeff α b (l • z) *
      ((rootDir D z : E3 → ℝ) x * (rootDir D z : E3 → ℝ) y) := by
  have he (w : R3) : coeff α b (l • w) = coeff α (l • b) w := by
    rw [coeff,coeff,real_inner_smul_left,real_inner_smul_right]
  rw [map_sub,he,he,root_kernel]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [he]
  change _ = _ * (((rootNorm D)⁻¹ * D.g (euclid x-z)) * ((rootNorm D)⁻¹ * D.g (euclid y-z)))
  have := rootNorm_pos D
  field_simp

lemma coeff_growth {l : ℝ} (hl : 1 ≤ l) (α : ℝ) (b z : R3) :
    |coeff α b (l • z)| ≤ l * (|α| + 2*‖b‖) * (1+‖z‖) := by
  rw [coeff,real_inner_smul_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans hl),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm b z) (zero_le_one.trans hl)
  linarith only [h,le_mul_of_one_le_left (abs_nonneg α) hl,
    show 0 ≤ l * |α| * ‖z‖ by positivity,show 0 ≤ l * ‖b‖ by positivity]

end
end ConformalPhi4.Limit
