import ConformalQFT.MeshQLimit
import ConformalQFT.ShellShape
import ConformalPhi4.BMSRealKernels

/-! The singular power differences as a fixed point in the weighted
kernel space. Their norm bound is inherited from the lattice estimate. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap FourierTransform Real
open private dilate_data_ae from ConformalPhi4.BMSKernel
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {s : ℝ} (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) {L : ℕ} {w : WeightedKernels}

include hu he in
lemma limit_isometry (A : Set ℝ) (ha : A ⊆ Ioi 1) (T : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    Shell.limitKernel F s A (T x) = Shell.limitKernel F s A x := by
  simp only [Shell.target_formula ⟨he.1.le,he.2⟩ hu ha,← T.map_smul,
    Shell.Shape.radial_of_transform u _ hu T]

include hu he in
lemma limiting_reflect (i p : Fin 3) (x : R3) :
    limitingKernel F s u p (reflectCoord i x) = limitingKernel F s u p x := by
  let T := reflectCoordIso i
  change limitingKernel F s u p (T x) = _
  simp only [limitingKernel,low,limit_isometry hu he _ (Subset.refl _) T,
    uncut,← T.map_smul,Shell.Shape.radial_of_transform u _ hu T]

include hu he hz in
lemma uncut_dilate {r : ℝ} (hr : 0 < r) {x : R3} (hx : x ≠ 0) :
    uncut s u x = r^(3-2*s) * uncut s u (r • x) := by
  let t := ‖r • x‖⁻¹
  have hp : 0 < ‖r • x‖ := norm_pos_iff.mpr (smul_ne_zero hr.ne' hx)
  have ht : 0 < t := inv_pos.mpr hp
  have h : 1/128 ≤ ‖t • r • x‖ := by
    rw [norm_smul_of_nonneg ht.le,show t * ‖r • x‖ = 1 from inv_mul_cancel₀ hp.ne']
    norm_num
  have hs : s ∈ Icc (3/4:ℝ) (4/5) := ⟨he.1.le,he.2⟩
  rw [uncut_eq hs hu hz ht h,uncut_eq hs hu hz (mul_pos ht hr) (by rwa [mul_smul]),
    mul_smul,Real.mul_rpow ht.le hr.le,mul_comm (t^_),mul_assoc]

def weightedLimit (F : ℝ → ℝ) (s : ℝ) (u : R3 → ℝ) (p : Fin 3) (x : R3) :=
  (‖x‖ ^ kernelExponent p) • limitingKernel F s u p x

include hB hF hn hu hz he in
lemma weighted_limit (p : Fin 3) {A : ℝ}
    (ha : ∀ k : ℕ, KernelBound (3^k) A (orbitKernel F s 3 k)) :
    AEStronglyMeasurable (weightedLimit F s u p) MeasureTheory.volume ∧
    ∀ᵐ x ∂MeasureTheory.volume, ‖weightedLimit F s u p x‖ ≤ A := by
  let z (n : ℕ) (x : R3) := nearest (3^n) x.ofLp
  let f (n : ℕ) (x : R3) := (‖point (3^n) (z n x)‖ ^ kernelExponent p) •
    orbitKernel F s 3 n p (z n x)
  have hm (n) : Measurable (z n) :=
    (nearest_meas _).comp (PiLp.continuous_ofLp 2 _).measurable
  have hf (n) : Measurable (f n) :=
    ((((measurable_of_countable (point (3^n))).comp (hm n)).norm.pow_const _).smul
      ((measurable_of_countable (orbitKernel F s 3 n p)).comp (hm n)))
  have ht : ∀ᵐ x ∂MeasureTheory.volume, Tendsto (fun n => f n x) atTop
      (𝓝 (weightedLimit F s u p x)) := by
    filter_upwards [MeasureTheory.volume.ae_ne (0:R3)] with x hx
    have hH := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3:ℕ))
    have hl : Tendsto (fun n => point (3^n) (z n x)) atTop (𝓝 x) :=
      (DCutoff.euclid.continuous.tendsto _).comp (snap_limit hH x.ofLp)
    have hs : Tendsto (fun n => siteAt 3 n (z n x)) atTop (𝓝 x) := by
      simpa only [siteAt,spacing,point,Nat.cast_pow,Nat.cast_ofNat] using hl
    have hv := accumulated_limit hB hF hn hu hz he (by norm_num : (1:ℝ) < 3)
      tendsto_id hs hx (p.val+1)
    exact (hl.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))).smul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hv)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) ht,?_⟩
  filter_upwards [ht] with x h
  refine le_of_tendsto h.norm (Eventually.of_forall fun n => ?_)
  dsimp only [f]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖point (3^n) (z n x)‖ ^ kernelExponent p)]
  have hq : 0 ≤ kernelExponent p := by unfold kernelExponent; positivity
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (point_le_radius _ _) hq) (norm_nonneg _)).trans
    (ha n p (z n x)).2

include hB hF hn in
theorem weighted_exists :
    ∃ A > (0:ℝ), ∀ s ∈ Ioc (3/4:ℝ) (4/5), ∀ u : 𝓢(R3,ℝ),
    (∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F s ‖p‖ : ℂ)) →
    (∀ x, 1/128 ≤ ‖x‖ → u x = 0) →
    ∃ w : WeightedKernels, RepresentsKernel F s u w ∧ w.kernelNorm ≤ A ∧ RealKernelData w.data := by
  obtain ⟨A,hA,H⟩ := uniform_control hB hF hn
  refine ⟨A,hA,fun s hs u hu hz => ?_⟩
  have hd (p) := weighted_limit hB hF hn hu hz hs p (A := A) (fun k => by
    simpa only [Nat.cast_ofNat] using (H s hs 3 (by decide) k).2.1)
  have hm (p) : MemLp (weightedLimit F s u p) ∞ MeasureTheory.volume :=
    memLp_top_of_bound (hd p).1 A (hd p).2
  let w : WeightedKernels := {
    data := fun p => (hm p).toLp _
    supported := by
      intro p
      filter_upwards [(hm p).coeFn_toLp] with x hx hy
      have h := prefix_support ⟨hs.1.le,hs.2⟩ hu hz (x := x) (by linarith)
      simp only [hx,weightedLimit,limitingKernel,low,sub_eq_zero.mp h,sub_self,
        Complex.ofReal_zero,smul_zero]
    symmetric := by
      intro i p
      have h := (hm p).coeFn_toLp
      refine ((reflectCoord_qmp i).ae_eq h).trans (EventuallyEq.trans ?_ h.symm)
      exact Eventually.of_forall fun x => by
        simp only [Function.comp_apply,weightedLimit,norm_reflectCoord,limiting_reflect hu hs] }
  have hw : RepresentsKernel F s u w := by
    intro p
    filter_upwards [MeasureTheory.volume.ae_ne (0:R3),
      (w.weight_rep p).trans (hm p).coeFn_toLp] with x hx h
    exact smul_right_injective ℂ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) (kernelExponent p)).ne' h
  refine ⟨w,hw,ciSup_le fun p => ?_,w.real_rep_iff.mp fun p => ?_⟩
  · change ‖(hm p).toLp (weightedLimit F s u p)‖ ≤ _
    rw [Lp.norm_toLp,eLpNorm_exponent_top]
    exact ENNReal.toReal_le_of_le_ofReal hA.le (eLpNormEssSup_le_of_ae_bound (hd p).2)
  · filter_upwards [hw p] with x hx
    rw [hx,limitingKernel,Complex.ofReal_im]

include hu hz in
theorem weighted_fixed {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) (1/5)) (hs : s = power ε)
    (hl : 1 ≤ (L:ℝ)) (hw : RepresentsKernel F s u w)
    {v : WeightedKernels} (hv : CovarianceKernels L ε (continuumCov F s) v) :
    v + w.dilate L (scalingDimension ε) hl = w := by
  subst s
  have he := power_interval hε
  have hp := zero_lt_one.trans_le hl
  refine weighted_ext (funext fun p => Lp.ext ?_)
  have h (p : Fin 3) : (w.data p : R3 → ℂ) =ᵐ[MeasureTheory.volume] weightedLimit F (power ε) u p := by
    filter_upwards [w.weight_rep p,hw p] with x hx hy
    rw [← hx,hy,weightedLimit]
  filter_upwards [MeasureTheory.volume.ae_ne (0:R3),Lp.coeFn_add (v.data p)
    ((w.dilate L (scalingDimension ε) hl).data p),v.weight_rep p,hv p,h p,
    dilate_data_ae hl (scalingDimension ε) w p,
    (Measure.quasiMeasurePreserving_smul MeasureTheory.volume hp.ne').ae_eq (h p)]
    with x hx ha hb hc hd hf hg
  have ht : (L:ℝ) ^ (2*((p.val:ℝ)+1)*scalingDimension ε-kernelExponent p) *
      ‖(L:ℝ) • x‖ ^ kernelExponent p =
      ‖x‖ ^ kernelExponent p * ((L:ℝ)^(3-2*power ε))^(p.val+1) := by
    rw [norm_smul_of_nonneg hp.le,Real.mul_rpow hp.le (norm_nonneg _),
      ← mul_assoc,← Real.rpow_add hp,sub_add_cancel,← Real.rpow_mul_natCast hp.le,mul_comm,
      ← Contour.dimension]
    push_cast
    congr 2
    ring
  change (v.data p + (w.dilate L (scalingDimension ε) hl).data p) x = w.data p x
  change w.data p ((L:ℝ) • x) = weightedLimit F (power ε) u p ((L:ℝ) • x) at hg
  rw [ha,Pi.add_apply,← hb,hc,← Contour.dimension,continuum_power,Contour.dimension,
    hd,hf,WeightedKernels.dilatedData,hg]
  simp only [weightedLimit]
  rw [smul_smul,ht,mul_smul,← smul_add]
  congr 1
  change (↑(limitAdded F (power ε) L (p.val+1) x) : ℂ) + _ = _
  simp only [limitingKernel]
  rw [uncut_dilate hu hz he hp hx,limitAdded,Complex.real_smul,← Complex.ofReal_mul,
    ← Complex.ofReal_add,mul_pow,mul_pow]
  congr 1
  ring

end
end ConformalQFT.Lattice.Mesh
