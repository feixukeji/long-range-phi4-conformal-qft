import ConformalPhi4.UV.Marked.Patch
import ConformalPhi4.UV.Marked.Average

/-! 在深度 n+1 平均半径 1/L 的检验，每个中心可用深度 n 的读数。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
open Set Smear
open Abstract (scale scale_apply)
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {H : Ready W w e} {O : Orbit P e}
variable {R M K B : ℝ} {f : Test}

def region (R : ℝ) := Metric.closedBall (0:R3) (R+1)
def coeff (R l d : ℝ) := volume.real (region R) * l^d

lemma coeff_nn (R d : ℝ) {l : ℝ} (hl : 0 < l) : 0 ≤ coeff R l d := by
  unfold coeff; positivity

def piece (R l d : ℝ) (f : Test) (y : R3) :=
  tr y (scale d (Real.log l⁻¹) (patch l (coeff R l d) f y))

lemma piece_apply (R d : ℝ) {l : ℝ} (hl : 0 < l) (f : Test) (y x : R3) :
    piece R l d f y x = (l^3 * kernel (l • (x-y))) * (volume.real (region R) * f x) := by
  rw [piece,tr_apply,scale_apply,Real.exp_log (inv_pos.mpr hl),inv_inv,
    patch_apply,inv_smul_smul₀ hl.ne',show y+(x-y)=x by abel,coeff]
  have he : l⁻¹ ^ (d-3) * l^d = l^3 := by
    rw [Real.inv_rpow hl.le,← Real.rpow_neg hl.le,← Real.rpow_add hl]
    rw [show -(d - 3) + d = (3:ℝ) by ring,Real.rpow_ofNat]
  rw [← he]; ring

lemma piece_mass (d : ℝ) {l : ℝ} (hl : 1 ≤ l) (hf : InBall R f) (x : R3) :
    (∫ y in region R, piece R l d f y x) = volume.real (region R) * f x := by
  have h := zero_lt_one.trans_le hl
  simp_rw [piece_apply R d h]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integral_mul_const,mass_kernel h,one_mul]
  intro y hy
  by_cases hx : R < ‖x‖
  · simp [hf x hx]
  rw [kernel_ball _ ?_,mul_zero,zero_mul]
  have hu : R+1 < ‖y‖ := lt_of_not_ge (fun he => hy (mem_closedBall_zero_iff.mpr he))
  have hz : 1 < ‖x-y‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le y x]
  rw [norm_smul,Real.norm_of_nonneg h.le]
  exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _) hl)

lemma limit_scale (H : Ready W w e) (O : Orbit P e) (n : ℕ) (f : Test) :
    bareLimit H O (n+1) (scale (scalingDimension e) (Real.log (P.L:ℝ)⁻¹) f) =
      bareLimit H O n f := by
  have hl := zero_lt_one.trans P.L1
  have ht : ((P.L:ℝ)^(n+1))⁻¹ / Real.exp (Real.log (P.L:ℝ)⁻¹) = ((P.L:ℝ)^n)⁻¹ := by
    rw [Real.exp_log (inv_pos.mpr hl),pow_succ,mul_inv,mul_div_cancel_right₀ _ (inv_ne_zero hl.ne')]
  simp only [bareLimit,value,observe,fU_scale (inv_pos.mpr (pow_pos hl _)),ht]

theorem piece_cont (R d : ℝ) {l : ℝ} (hl : 0 < l) (f : Test) :
    Continuous fun z : R3 × R3 => piece R l d f z.1 z.2 := by
  simp_rw [piece_apply R d hl]
  have hx : Continuous (fun z : R3 × R3 => kernel (l • (z.2 - z.1))) :=
    kernel.continuous.comp ((continuous_snd.sub continuous_fst).const_smul l)
  exact (hx.const_mul (l^3)).mul ((f.continuous.comp continuous_snd).const_mul _)

lemma piece_limit (H : Ready W w e) (O : Orbit P e) (n : ℕ) (R : ℝ) (f : Test) (y : R3) :
    bareLimit H O (n+1) (piece R P.L (scalingDimension e) f y) =
    bareLimit H O n (patch P.L (coeff R P.L (scalingDimension e)) f y) := by
  let p := patch P.L (coeff R P.L (scalingDimension e)) f y
  have hb : InBall 1 p := patch_ball _ _ _ _
  have hc := scale_cs (scalingDimension e) (Real.log (P.L:ℝ)⁻¹) (f := p) hb.compact
  exact (limit_tr H O (n+1) y hc).trans (limit_scale H O n p)

theorem patch_le (H : Ready W w e) (O : Orbit P e) {n : ℕ}
    (hr : 0 ≤ R) (hf : InBall R f)
    (hp : ∀ y, bareLimit H O n (patch P.L (coeff R P.L (scalingDimension e)) f y) ≤ B) :
    bareLimit H O (n+1) f ≤ B := by
  have hl := zero_lt_one.trans P.L1
  have hs : IsCompact (region R) := isCompact_closedBall _ _
  have hv : volume (region R) ≠ 0 :=
    (Metric.measure_closedBall_pos volume (0:R3) (by positivity : 0 < R+1)).ne'
  refine average_le (H := H) (O := O) (n := n+1) hf hs hv
    (piece R P.L (scalingDimension e) f) ?_ (piece_cont R _ hl f)
    (piece_mass (scalingDimension e) P.L1.le hf)
  intro y _
  refine ⟨fun x hx => ?_,(piece_limit H O n R f y).le.trans (hp y)⟩
  rw [piece_apply _ _ hl,hf x hx,mul_zero,mul_zero]

def ProbeBounds (H : Ready W w e) (O : Orbit P e) :=
  ∀ t : ℝ, ∃ B : ℝ, ∀ n, bareLimit H O n (t • kernel) ≤ B

lemma ProbeBounds.interval (h : ProbeBounds H O) (T : ℝ) :
    ∃ B : ℝ, ∀ n, ∀ t : ℝ, |t| ≤ T → bareLimit H O n (t • kernel) ≤ B := by
  let D := |T|+1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨U,hU⟩ := h D
  obtain ⟨V,hV⟩ := h (-D)
  refine ⟨max U V,fun n t ht => ?_⟩
  have ht' : |t| ≤ D := ht.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  let a := (D+t)/(2*D)
  let b := (D-t)/(2*D)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp ht').1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (abs_le.mp ht').2) (by positivity)
  have hs : a+b = 1 := by unfold a b; field_simp; ring
  have hh := limit_convex H O n (kernel_ball.smul D).compact
    (kernel_ball.smul (-D)).compact ha hb hs
  rw [smul_smul,smul_smul,← add_smul,show a*D+b*(-D)=t by unfold a b; field_simp; ring] at hh
  refine hh.trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left ((hU n).trans (le_max_left U V)) ha)
    (mul_le_mul_of_nonneg_left ((hV n).trans (le_max_right U V)) hb)).trans_eq
      (by rw [← add_mul,hs,one_mul])

lemma patch_split (H : Ready W w e) (O : Orbit P e) {n : ℕ} {l c : ℝ} {y : R3}
    (hk : bareLimit H O n ((2*c*f y) • kernel) ≤ B)
    (hr : bareLimit H O n (remainder l c f y) ≤ B) :
    bareLimit H O n (patch l c f y) ≤ B := by
  have hh := limit_convex H O n (kernel_ball.smul (2*c*f y)).compact
    (rem_ball l c f y).compact (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  rw [← smul_add,remainder,add_sub_cancel,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at hh
  unfold remainder at hr
  linarith only [hh,hk,hr]

end
end ConformalPhi4.Flow.FC.UV.Marked
