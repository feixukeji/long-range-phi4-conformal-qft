import ConformalPhi4.Point.Fourth

/-! 把全部 n+m 层高斯场一次平移。这里把 Volume.FineShift 的
周期和公式推广到 m 任意，保留真实环面上的所有周期像。 -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS BMS.FluctuationLaw Classical
open Tiling Dynamics
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε g m : ℝ} {A : D.Dynamics P ε} {f : Limit.Test} {H : Sm} {B : Finset Blk}
    {a n q l : ℕ} {γ : Measure Sm}

def allBand (_A : D.Dynamics P ε) (n l : ℕ) (x : E3) :=
  D.P (scalingDimension ε) ((P.L:ℝ)^l)⁻¹ ((P.L:ℝ)^n) (euclid x)

def allShift (A : D.Dynamics P ε) (n l : ℕ) (f : Limit.Test) : Sm :=
  Initial.smear D (dimension_low A) (inv_pos.mpr (scale_pos A l))
    ((inv_le_one_of_one_le₀ (one_le_pow₀ P.L1.le)).trans (one_le_pow₀ P.L1.le (n := n))) f

lemma allShift_value (A : D.Dynamics P ε) (n l : ℕ) (f : Limit.Test) (x : E3) :
    (allShift A n l f:E3 → ℝ) x = ∫ y, (f ∘ euclid) y * allBand A n l (x-y) := by
  rw [allShift,Initial.smear_eq,← int_R3]
  simp only [Function.comp_apply,allBand,map_sub]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

lemma allBand_cont (A : D.Dynamics P ε) (n l : ℕ) : Continuous (allBand A n l) :=
  (Cov141.PU_cont (dimension_low A) D.u_cont _ _).comp euclid.continuous

lemma allBand_support (A : D.Dynamics P ε) (n l : ℕ) (x : E3)
    (h : (P.L:ℝ)^l ≤ ‖x‖) : allBand A n l x = 0 := by
  have hx : ‖x‖ ≤ ‖euclid x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => PiLp.norm_apply_le (euclid x) i
  have hp := scale_pos A l
  refine Initial.slice_zero D (inv_pos.mpr hp)
    ((inv_le_one_of_one_le₀ (one_le_pow₀ P.L1.le)).trans (one_le_pow₀ P.L1.le)) _ ?_
  rw [← div_eq_inv_mul,le_div_iff₀ hp,one_mul]
  exact h.trans hx

lemma allShift_confined (A : D.Dynamics P ε) (n l : ℕ) {r : ℕ}
    (hr : (P.L:ℝ)^l + 2 ≤ (r:ℝ)) {f : Limit.Test}
    (hf : tsupport f ⊆ Metric.closedBall 0 1) :
    Confined (EndPoint.blocks r) (allShift A n l f) := by
  intro x hx
  have hz : ‖x‖ ≤ (P.L:ℝ)^l + 1 := by
    by_contra! he
    apply hx
    rw [allShift_value]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    by_cases hy : (f ∘ euclid) y = 0
    · exact mul_eq_zero_of_left hy _
    have hy' := Metric.mem_closedBall.mp (hf (subset_tsupport f hy))
    rw [dist_zero_right] at hy'
    have hy'' : ‖y‖ ≤ ‖euclid y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (euclid y) i
    have ht := norm_add_le (x-y) y
    rw [sub_add_cancel] at ht
    exact mul_eq_zero_of_right _ (allBand_support A n l _ (by linarith))
  let z := euclid x
  refine ⟨Blk.mk 0 (nearest z),Initial.mem_blocks.mpr fun i => ?_,
    mem_cube.mpr fun i => nearest_bound z i⟩
  have hi : |z i| ≤ ‖x‖ := norm_le_pi_norm x i
  have h : |(nearest z i : ℝ)| ≤ r := by
    rw [abs_le]
    have ha := abs_le.mp hi
    have hb := abs_le.mp (nearest_bound z i)
    constructor <;> linarith
  exact_mod_cast h

theorem full_wrap (A : D.Dynamics P ε) (n l : ℕ) (ha : 0 < a) (hf : HasCompactSupport f)
    (hh : CompactPath (allShift A n l f)) [NeZero a] (x : E3) :
    (∫ y, (f ∘ euclid) y * ∑' z : Grid, allBand A n l (x-y+move a z)) =
      (wrap a hh:E3 → ℝ) x := by
  have hj := test_bc hf
  obtain ⟨b,hb⟩ := hj.supp
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨r,hr⟩ := exists_nat_gt (((P.L:ℝ)^l+‖x‖+b)/(a:ℝ))
  let S := box 0 r
  have he (z : Grid) (hz : z ∉ S) (y : E3) :
      (f ∘ euclid) y * allBand A n l (x-y+move a z) = 0 := by
    by_cases h : b < ‖y‖
    · rw [hb y h,zero_mul]
    by_cases hw : (P.L:ℝ)^l ≤ ‖x-y+move a z‖
    · rw [allBand_support A n l _ hw,mul_zero]
    have hm : ‖move a z‖ ≤ (P.L:ℝ)^l+‖x‖+b := by
      have ht := norm_sub_le (x-y+move a z) (x-y)
      rw [add_sub_cancel_left] at ht
      linarith [norm_sub_le x y]
    exfalso; apply hz; refine mem_box.mpr fun i => ?_
    have hu : ‖(a:ℝ)*(z i:ℝ)‖ ≤ (P.L:ℝ)^l+‖x‖+b := (norm_le_pi_norm (move a z) i).trans hm
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hap,mul_comm,← le_div_iff₀ hap] at hu
    rw [Pi.zero_apply,sub_zero]; exact_mod_cast (hu.trans_lt hr).le
  have h₁ (y) : (f ∘ euclid) y * ∑' z : Grid, allBand A n l (x-y+move a z) =
      ∑ z ∈ S, (f ∘ euclid) y * allBand A n l (x-y+move a z) := by
    rw [← tsum_mul_left]; exact tsum_eq_sum fun z hz => he z hz y
  have h₂ (z : Grid) : (allShift A n l f:E3 → ℝ) (x+move a z) =
      ∫ y, (f ∘ euclid) y * allBand A n l (x-y+move a z) := by
    rw [allShift_value A n l f]
    simp_rw [add_sub_right_comm x (move a z)]
  change _ = ∑' z : Grid, (allShift A n l f:E3 → ℝ) (x + move a z)
  simp_rw [h₁,h₂]
  erw [integral_finsetSum S (fun z _ => (hj.mul_cont ((allBand_cont A n l).comp
    (show Continuous (fun y => x-y+move a z) by fun_prop))).integrable)]
  symm; apply tsum_eq_sum; intro z hz; simp_rw [he z hz]; simp


variable [NeZero P.L] (A : D.Dynamics P ε)
    (h : D.Gaussian (scalingDimension ε) P.L (n+l) q γ)
    (hf : HasCompactSupport f) (hh : CompactPath (allShift A n l f))
include h hf hh

lemma full_cov_scaled (x : E3) :
    ((P.L:ℝ)^n)^(scalingDimension ε) *
      (∫ ζ, (ζ:E3 → ℝ) ((P.L:ℝ)^n • x) * smearSource (frontSource A n f) ζ ∂γ) =
      (wrap (sideAt P.L q l) hh:E3 → ℝ) x := by
  let L := (P.L:ℝ)^n
  let Δ := scalingDimension ε
  have ht (y : E3) :
      (∫ ζ, (L^Δ * (ζ:E3 → ℝ) (L • x)) * (L^Δ * (ζ:E3 → ℝ) (L • y)) ∂γ) =
        ∑' z : Grid, allBand A n l (x-y+move (sideAt P.L q l) z) := by
    have hz := Gaussian.rescaled_covariance (N := n) (m := l) h P.odd.pos (euclid x) (euclid y)
    rw [← sideAt_real] at hz
    simp only [← map_smul] at hz
    exact hz
  rw [← full_wrap A n l (NeZero.pos _) hf hh,smear_cov P.odd.pos h (front_bc A n hf),
    push_front A n f (fun x' => ∫ ζ, (ζ:E3 → ℝ) ((P.L:ℝ)^n • x) * (ζ:E3 → ℝ) x' ∂γ),
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← ht y]
  simp_rw [mul_mul_mul_comm (L^Δ) _ (L^Δ),integral_const_mul]
  unfold L Δ; ring

theorem full_cov (x : E3) :
    (∫ ζ, (ζ:E3 → ℝ) x * smearSource (frontSource A n f) ζ ∂γ) =
      (shrink A n (wrap (sideAt P.L q l) hh):E3 → ℝ) x := by
  have hp := scale_pos A n
  have ht := full_cov_scaled A h hf hh (((P.L:ℝ)^n)⁻¹ • x)
  rw [smul_inv_smul₀ hp.ne'] at ht
  rw [shrink,scl_apply,← ht,Real.rpow_neg hp.le,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']

theorem whole_variance :
    Var[smearSource (frontSource A n f);γ] = ∫ x, (f ∘ euclid) x * (wrap (sideAt P.L q l) hh:E3 → ℝ) x := by
  rw [smear_variance P.odd.pos h (front_bc A n hf),
    push_front A n f (fun x => ∫ ζ, (ζ:E3 → ℝ) x * smearSource (frontSource A n f) ζ ∂γ),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_left_comm,full_cov_scaled A h hf hh]


omit [NeZero P.L] h in
theorem all_variance :
    ∀ᶠ q in atTop, ∀ γ, D.Gaussian (scalingDimension ε) P.L (n+l) q γ →
      Var[smearSource (frontSource A n f);γ] =
        Limit.variance D (scalingDimension ε) P.L n l f := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  obtain ⟨b,hb⟩ := (test_bc hf).supp
  have hu : Tendsto (fun q => sideAt P.L q l) atTop atTop := tendsto_atTop_mono
    (fun q => (Nat.le_add_right q 3).trans (sideAt_ge P.odd.pos _ _)) tendsto_id
  filter_upwards [hu.eventually (wrap_range hh b)] with q hq γ hg
  rw [whole_variance A hg hf hh,Limit.variance]
  conv_lhs => rw [← int_R3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (f ∘ euclid) x.ofLp * _ = (f ∘ euclid) x.ofLp * _
  by_cases hx : b < ‖x.ofLp‖
  · rw [hb x.ofLp hx,zero_mul,zero_mul]
  rw [hq _ (le_of_not_gt hx),allShift,Initial.smear_eq]
  rfl

end
end ConformalPhi4.Volume
