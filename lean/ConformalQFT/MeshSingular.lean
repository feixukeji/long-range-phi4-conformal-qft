import ConformalQFT.MeshBlocks
import ConformalQFT.MeshDyadic
import ConformalQFT.MeshRiemann
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Riemann sums with a single integrable power singularity. Each summand
is spread over its half-open cell, so the site at zero is covered by the
same almost-everywhere majorant as all other sites. -/

namespace ConformalQFT.Lattice.Mesh

open MeasureTheory Set ConformalPhi4 Filter Topology

namespace Singular

noncomputable section

def index (H : ℕ) (x : R3) : Site := fun i => ⌊x i * H⌋

lemma index_measurable (H : ℕ) : Measurable (index H) := by
  refine measurable_pi_lambda _ fun i => ?_
  have hm : Measurable (fun x : R3 => x i) := (PiLp.continuous_apply 2 _ i).measurable
  unfold index
  fun_prop

lemma coord_error {H : ℕ} (hH : 0 < H) (x : R3) (i : Fin 3) :
    ‖(point H (index H x) - x) i‖ ≤ (H:ℝ)⁻¹ := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  change ‖(H:ℝ)⁻¹ * (⌊x i * H⌋ : ℝ) - x i‖ ≤ _
  rw [Real.norm_eq_abs, ← div_eq_inv_mul, ← one_div, abs_le]
  constructor
  · rw [le_sub_comm, sub_neg_eq_add, ← add_div, le_div_iff₀ hp]
    exact (Int.lt_floor_add_one _).le
  · exact (sub_nonpos.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _))).trans (by positivity)

lemma cell_error {H : ℕ} (hH : 0 < H) (x : R3) :
    ‖point H (index H x) - x‖ ≤ 2 * (H:ℝ)⁻¹ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (coord_error hH x i) 2)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (H:ℝ)⁻¹]

lemma point_limit {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (x : R3) :
    Tendsto (fun n => point (H n) (index (H n) x)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n => (H n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hH
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n => 2 * (H n:ℝ)⁻¹) atTop (𝓝 0) by
      simpa using ht.inv_tendsto_atTop.const_mul 2))
  filter_upwards [hH.eventually (eventually_gt_atTop 0)] with n hn using cell_error hn x

lemma fiber_volume {H : ℕ} (hH : 0 < H) (z : Site) :
    MeasureTheory.volume.real {x | index H x = z} = ((H:ℝ)⁻¹)^3 := by
  let B := univ.pi fun i => Ico ((z i:ℝ)/H) ((z i:ℝ)/H + (H:ℝ)⁻¹)
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  have he : {x | index H x = z} = (WithLp.ofLp : R3 → Fin 3 → ℝ) ⁻¹' B := by
    ext x
    simp only [Set.mem_ofPred_eq, funext_iff, B, mem_preimage, Set.mem_pi, mem_univ, forall_const]
    refine forall_congr' fun i => ?_
    rw [index, Int.floor_eq_iff, mem_Ico, ← one_div, ← add_div,
      div_le_iff₀ hp, lt_div_iff₀ hp]
  have hm : MeasurableSet B := MeasurableSet.univ_pi fun i => measurableSet_Ico
  rw [measureReal_def, he, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    hm.nullMeasurableSet]
  unfold B
  rw [volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.toReal_ofReal (by positivity : 0 ≤ (H:ℝ)⁻¹)]

lemma cell_integral {H : ℕ} (hH : 0 < H) (a : Site → ℝ)
    (hi : Integrable (fun x => a (index H x))) :
    (∫ x, a (index H x)) = (∑' z, a z) / (H:ℝ)^3 := by
  let B (z : Site) := {x | index H x = z}
  have hm (z : Site) : MeasurableSet (B z) :=
    (index_measurable H) (measurableSet_singleton z)
  have hd : Pairwise (fun z w => Disjoint (B z) (B w)) := by
    intro z w h
    exact Set.disjoint_left.mpr fun x (hz : index H x = z) (hw : index H x = w) =>
      h (hz.symm.trans hw)
  have hu : ⋃ z, B z = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨index H x, rfl⟩
  rw [← setIntegral_univ, ← hu, integral_iUnion hm hd hi.integrableOn, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  have he : (∫ x in B z, a (index H x)) = ∫ _x in B z, a z :=
    setIntegral_congr_fun (hm z) fun x hx => congrArg a (show index H x = z from hx)
  rw [he, setIntegral_const, smul_eq_mul, show MeasureTheory.volume.real (B z) = _ from
    fiber_volume hH z, inv_pow, div_eq_inv_mul]

lemma power_bound {H : ℕ} (hH : 0 < H) {b : ℝ} (hb : 0 < b) {x : R3} (hx : x ≠ 0) :
    (max ‖point H (index H x)‖ (H:ℝ)⁻¹)^(-b) ≤ 3^b * ‖x‖^(-b) := by
  have hnorm : ‖x‖ ≤ ‖point H (index H x)‖ + 2 * (H:ℝ)⁻¹ := by
    have h := norm_sub_le (point H (index H x)) (point H (index H x) - x)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl (cell_error hH x))
  have hle : ‖x‖/3 ≤ max ‖point H (index H x)‖ (H:ℝ)⁻¹ := by
    linarith [le_max_left ‖point H (index H x)‖ (H:ℝ)⁻¹,
      le_max_right ‖point H (index H x)‖ (H:ℝ)⁻¹]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hb.le)).trans_eq ?_
  rw [Real.div_rpow (norm_nonneg _) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    div_inv_eq_mul, mul_comm]

end
end Singular

open Singular

theorem singular_riemann {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) {b C : ℝ} (hb : b ∈ Ioo (0:ℝ) 3) (hC : 0 < C)
    {f : R3 → ℝ} (hc : ContinuousOn f ({0}ᶜ : Set R3)) (hf : HasCompactSupport f)
    (g : ℕ → Site → ℝ) {K : Set R3} (hK : IsCompact K) (hs : ∀ n z, point (H n) z ∉ K → g n z = 0)
    (h₁ : ∀ n z, 0 < H n → |g n z| ≤ C * (max ‖point (H n) z‖ (H n:ℝ)⁻¹)^(-b))
    (hg : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (z : ℕ → Site) (x : R3), x ≠ 0 →
      Tendsto (fun i => point (H (k i)) (z i)) atTop (𝓝 x) → Tendsto (fun i => g (k i) (z i)) atTop (𝓝 (f x))) :
    Integrable f ∧ Tendsto (fun n => (∑' z, g n z) / (H n:ℝ)^3) atTop (𝓝 (∫ x, f x)) := by
  let F (n : ℕ) (x : R3) := g n (index (H n) x)
  let w (x : R3) := C * 3^b * ‖x‖^(-b)
  have hw : LocallyIntegrable w MeasureTheory.volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := C * 3^b) (α := b) (by simp [R3])
      (by simpa [R3] using hb.2) (ae_of_all _ fun x => ?_) ?_
    · unfold w
      rw [Real.norm_of_nonneg (by positivity)]
    · exact (show Measurable w by unfold w; fun_prop).aestronglyMeasurable
  have hm (n : ℕ) : AEStronglyMeasurable (F n) MeasureTheory.volume :=
    ((measurable_of_countable (g n)).comp (index_measurable (H n))).aestronglyMeasurable
  have hp := hH.eventually (eventually_gt_atTop 0)
  have hlim (x : R3) (hx : x ≠ 0) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    hg id tendsto_id (fun n => index (H n) x) x hx (point_limit hH x)
  have hbound (n : ℕ) (hn : 0 < H n) (x : R3) (hx : x ≠ 0) : ‖F n x‖ ≤ w x := by
    unfold w
    rw [Real.norm_eq_abs, mul_assoc]
    exact (h₁ _ _ hn).trans (mul_le_mul_of_nonneg_left (power_bound hn hb.1 hx) hC.le)
  refine ⟨?_, ?_⟩
  · refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp ?_
    refine Integrable.mono' (hw.integrableOn_isCompact hf.isCompact)
      (measurable_of_continuousOn_compl_singleton 0 hc).aestronglyMeasurable
      (ae_restrict_of_ae ?_)
    filter_upwards [MeasureTheory.volume.ae_ne (0:R3)] with x hx
    exact le_of_tendsto (hlim x hx).norm (hp.mono fun n hn => hbound n hn x hx)
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    let A := Metric.closedBall (0:R3) (R+2)
    have hi : Integrable (A.indicator w) := (integrable_indicator_iff measurableSet_closedBall).mpr
      (hw.integrableOn_isCompact (isCompact_closedBall _ _))
    have hb' : ∀ᶠ n in atTop, ∀ᵐ x, ‖F n x‖ ≤ A.indicator w x := by
      filter_upwards [hp] with n hn
      filter_upwards [MeasureTheory.volume.ae_ne (0:R3)] with x hx
      by_cases ha : x ∈ A
      · rw [indicator_of_mem ha]
        exact hbound n hn x hx
      have hnot : point (H n) (index (H n) x) ∉ K := by
        intro hk
        apply ha
        rw [show A = Metric.closedBall (0:R3) (R+2) from rfl, mem_closedBall_zero_iff]
        have h := norm_sub_le (point (H n) (index (H n) x)) (point (H n) (index (H n) x) - x)
        rw [sub_sub_cancel] at h
        have hd : (H n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ H n from hn))
        linarith [cell_error hn x, hR _ hk]
      rw [indicator_of_notMem ha, show F n x = 0 from hs n _ hnot, norm_zero]
    have hl : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
      (MeasureTheory.volume.ae_ne (0:R3)).mono hlim
    refine (tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
      hb' hi hl).congr' ?_
    filter_upwards [hp, hb'] with n hn hbn using cell_integral hn (g n) (hi.mono' (hm n) hbn)

end ConformalQFT.Lattice.Mesh
