import ConformalQFT.TwistEndCov
import ConformalQFT.MeshSquare

/-! A unit block has quadrature weights of total mass one. A pointwise
covariance bound therefore controls every sampled covariance row, including
on blocks meeting the seam of the twisted box. Combine the block and jet
estimates by convexity, without requiring independence. -/
namespace ConformalQFT.Lattice.Mesh.End
open MeasureTheory Set ConformalPhi4 Flow Flow.FC Tiling BMS Classical
open ProbabilityTheory Filter Topology
open scoped SchwartzMap ENNReal
open private GaussianSquare.quadrature GaussianSquare.sample_limit
  from ConformalPhi4.BMS.GaussianIntegral
open private GaussianSquare.exp_sum from ConformalPhi4.BMS.RegulatorMoment
open private sampled_bound from ConformalQFT.MeshSquare
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {q H : ℕ} {K : 𝓢(ℝ,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))

lemma block_moment (F : 𝓢(ℝ,ℝ)) {s : ℝ} (he : s ∈ Ioc (3/4:ℝ) (4/5))
    (hq : Odd q) (hH : Odd H) (a : MultiIndex) (l : Blk) {C b : ℝ}
    (hcov : ∀ x y, |partialCov K (H:ℝ)⁻¹ (lastCov F s q H) a a x y| ≤ C)
    (hb : 0 ≤ b) (hsmall : b * (C+1) ≤ 1/4) :
    let P := law hs F s hq hH
    let Y := fun φ => Real.exp (b * qI l (pa a) φ)
    Integrable Y P ∧ (∫ φ, Y φ ∂P) ≤ Real.exp 1 := by
  intro P Y
  let μ := MeasureTheory.volume.restrict (cb l)
  have hμ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ,cb_vol]; simp⟩
  obtain ⟨R,hR⟩ := (cube_compact l.pos).exists_bound_of_continuousOn continuousOn_id
  let r := max 0 R
  have hp : 0 ≤ r := le_max_left ..
  have hu : ∀ᵐ y ∂μ, ‖y‖ ≤ r := (ae_restrict_mem (cb_meas l)).mono fun y hy =>
    (hR y (cb_sub_cube hy)).trans (le_max_right ..)
  let S := (continuous_id (X := E3)).stronglyMeasurable.approxBounded r
  let Y' (n : ℕ) (φ : Sm) :=
    ENNReal.ofReal (Real.exp (b * ∫ y, (pa a φ : E3 → ℝ) (S n y) ^ 2 ∂μ))
  have eq (n : ℕ) (φ : Sm) := GaussianSquare.quadrature (U := cb l) (S n)
    (fun y => (pa a φ : E3 → ℝ) y ^ 2)
  have hm (n) : Measurable (Y' n) := by
    unfold Y' μ
    simp_rw [← eq]
    exact (Measurable.exp ((Finset.measurable_sum _ fun i _ =>
      (((ev_meas_at i.val).comp (pa_meas a)).pow_const 2).const_mul _).const_mul _)).ennreal_ofReal
  have hl (φ) : liminf (fun n => Y' n φ) atTop = ENNReal.ofReal (Y φ) :=
    (ENNReal.tendsto_ofReal ((GaussianSquare.sample_limit hp hu _
      ((sm_cont (pa a φ)).pow 2)).const_mul b).rexp).liminf_eq
  let G := partialCov K (H:ℝ)⁻¹ (lastCov F s q H) a a
  have hg : IsGaussianProcess (fun x φ => (pa a φ : E3 → ℝ) x) P :=
    partial_process hs (signed_gaussian (hq.mul hH) _) _ _
  have hz (x) : (∫ φ, (pa a φ : E3 → ℝ) x ∂P) = 0 :=
    partial_mean hs (signed_gaussian (hq.mul hH) _) (signed_mean (hq.mul hH) _) _ _ _
  have hbound : (∫⁻ φ, ENNReal.ofReal (Y φ) ∂P) ≤ ENNReal.ofReal (Real.exp 1) := by
    simp_rw [← hl]
    refine (lintegral_liminf_le hm).trans (le_trans liminf_le_limsup (limsup_le_of_le (h := ?_)))
    filter_upwards with n
    let w := fun i : (S n).range => μ.real (S n ⁻¹' {i.val})
    have hw (i) : 0 ≤ w i := ENNReal.toReal_nonneg
    have ht : ∑ i, w i = 1 := by
      simpa [w,μ,measureReal_def,cb_vol] using
        GaussianSquare.quadrature (U := cb l) (S n) (fun _ => 1)
    have hrow (i : (S n).range) : ∑ j, w j * |G i.val j.val| ≤ C+1 := by
      refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcov i.val j.val) (hw j)).trans ?_
      rw [← Finset.sum_mul,ht,one_mul]
      exact le_add_of_nonneg_right zero_le_one
    have h := sampled_bound (P := P) (pa_meas a) (fun ι _ x v =>
      ((hg.comp_right x).smul v).hasGaussianLaw_fun_sum) hz (covariance hs F he hq hH a)
      (fun i : (S n).range => i.val) hw (fun y => (le_abs_self _).trans (hcov y y)) hb hsmall hrow
    rw [ht,one_mul] at h
    refine le_trans (le_of_eq ?_) (h.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))))
    refine lintegral_congr fun φ => ?_
    unfold Y' μ
    rw [← eq n φ]
  have hy (φ) : 0 ≤ Y φ := (Real.exp_pos _).le
  have hi : Integrable Y P :=
    ⟨((qI_meas l (pa_meas a)).const_mul b).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hy)).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hy)] at hbound
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hbound⟩

def components (q : ℕ) [NeZero q] := (blocks q) ×ˢ (mi 6)

lemma components_nonempty (q : ℕ) [NeZero q] : (components q).Nonempty :=
  ⟨(_,0),Finset.mem_product.mpr ⟨mem_blocks (0 : Volume.Site q),(zeroIndex 6).property⟩⟩

lemma radius_sq (q : ℕ) [NeZero q] (φ : Sm) :
    radius q φ ^ 2 = ∑ i ∈ components q, qI i.1 (pa i.2) φ := by
  unfold radius components
  change ‖(restrictSmooth 6 (by decide) (blocks q) φ).val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Finset.sum_product,← Finset.sum_coe_sort (blocks q)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,← Finset.sum_coe_sort (mi 6)]
  exact Finset.sum_congr rfl fun a _ => smoothL2_norm_sq l.val (pa a.val φ)

include hr in
theorem exponential_trace (F : 𝓢(ℝ,ℝ)) [NeZero q] (hq : Odd q) :
    ∃ κ₀ > (0:ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ s ∈ Ioc (3/4:ℝ) (4/5),
      ∀ {H : ℕ} (hH : Odd H),
      let P := law hs F s hq hH
      let R := fun φ => Real.exp (10*κ*radius q φ^2)
      Integrable R P ∧ (∫ φ, R φ ∂P) ≤ Real.exp 1 := by
  obtain ⟨C,hC,hcov⟩ := uniform_covariance hs hr F hq
  let N := ((components q).card:ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr (components_nonempty q))
  refine ⟨1/(40*N*(C+1)),by positivity,?_⟩
  intro κ hκ s he H hH P R
  have hk := hκ.1
  have hsmall : N*(10*κ)*(C+1) ≤ 1/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 40*N*(C+1))).mp hκ.2
    linarith
  let Y (i : Blk × MultiIndex) (φ : Sm) := Real.exp (N*(10*κ)*qI i.1 (pa i.2) φ)
  have hi (i) (h : i ∈ components q) : Integrable (Y i) P ∧ (∫ φ, Y i φ ∂P) ≤ Real.exp 1 :=
    block_moment hs F he hq hH i.2 i.1 (hcov s he H hH _ (Finset.mem_product.mp h).2)
      (by positivity) hsmall
  have hb (φ) : R φ ≤ (∑ i ∈ components q, Y i φ)/N := by
    unfold R Y
    rw [radius_sq,Finset.mul_sum]
    simp_rw [mul_assoc N]
    exact GaussianSquare.exp_sum _ (components_nonempty q) (fun i => 10*κ*qI i.1 (pa i.2) φ)
  have hj := (integrable_finsetSum (components q) fun i h => (hi i h).1).div_const N
  have hm : Measurable R := (((radius_meas q).pow_const 2).const_mul _).exp
  have hR : Integrable R P := hj.mono' hm.aestronglyMeasurable (ae_of_all _ fun φ =>
    (Real.norm_of_nonneg (show 0 ≤ R φ from (Real.exp_pos _).le)).trans_le (hb φ))
  refine ⟨hR,(integral_mono hR hj hb).trans ?_⟩
  rw [integral_div,integral_finsetSum _ fun i h => (hi i h).1,div_le_iff₀ hn]
  refine (Finset.sum_le_sum fun i h => (hi i h).2).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end
end ConformalQFT.Lattice.Mesh.End
