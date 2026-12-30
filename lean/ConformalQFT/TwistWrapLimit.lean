import ConformalQFT.TwistWrapUniform
import ConformalQFT.TwistTranslate
import ConformalQFT.MeshCompact
import ConformalPhi4.Limit.Region

/-! The jet restrictions on closed cubes determine the Sobolev data
continuously. The common source support also supplies one polymer for
all shifts and a common compact set for the variance Riemann sums. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped SchwartzMap FourierTransform Real ContDiff
open private jet data_jet continuous_data from ConformalQFT.MeshCompact
open private prefix_outside from ConformalQFT.MeshShift
noncomputable section
set_option maxHeartbeats 1600000

namespace Wrap

lemma restrictions {p : ℕ → R3 → ℝ} {q : R3 → ℝ}
    (hp : ∀ i, ContDiff ℝ ∞ (p i)) (hq : ContDiff ℝ ∞ q)
    (ht : ∀ a : MultiIndex, TendstoUniformly (fun i => diff _ (axes a) (p i))
      (diff _ (axes a) q) atTop) (X : Finset Blk) :
    Tendsto (fun i => restrictSmooth 6 (by decide) X (Band.field (hp i))) atTop
      (𝓝 (restrictSmooth 6 (by decide) X (Band.field hq))) := by
  have hu : Tendsto (fun i => jet X (Band.field (hp i))) atTop (𝓝 (jet X (Band.field hq))) := by
    refine tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun a => ?_
    refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_)
    filter_upwards [Metric.tendstoUniformly_iff.mp (ht a.val) δ hδ] with i hi x
    change dist ((pa a.val (Band.field hq) : E3 → ℝ) x.val)
      ((pa a.val (Band.field (hp i)) : E3 → ℝ) x.val) < δ
    rw [Band.derivative,Band.derivative]
    exact hi (DCutoff.euclid x.val)
  have hd := ((continuous_data X).tendsto _).comp hu
  simp only [Function.comp_def,data_jet] at hd
  exact tendsto_subtype_rng.mpr hd

lemma cover {L : ℕ} (hl : 1 < L) {R : ℝ} :
    ∃ Y : Finset Blk, IsPoly L 0 Y ∧ ∀ x : R3, ‖x‖ ≤ R+1 →
      ∃ b ∈ Y, x.ofLp ∈ Flow.FC.cube b.pos := by
  obtain ⟨r,hr⟩ := exists_nat_gt (R+2)
  refine ⟨Limit.blocks r,Limit.blocks_poly hl.le r,fun x hx =>
    ⟨Volume.block 0 (Volume.nearest x),Limit.mem_blocks.mpr fun i => ?_,
      mem_cube.mpr fun i => Volume.nearest_bound x i⟩⟩
  have hi : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have hh : |(Volume.nearest x i:ℝ)| ≤ r := by
    have hu := abs_le.mp hi
    have hv := abs_le.mp (Volume.nearest_bound x i)
    rw [abs_le]
    constructor <;> linarith
  exact_mod_cast hh

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)} {s : ℝ} {L : ℕ}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (hs : s ∈ Ioc (3/4:ℝ) (4/5)) (hl : 1 < L)

include hB hF hn hs hl in
lemma outside (k : ℕ) {p : R3 → ℝ} {R : ℝ}
    (hp : ∀ y ∈ tsupport p, ‖y‖ ≤ R) {x : R3} (hx : R+1 < ‖x‖) :
    shift F s L k p x = 0 := by
  have he (z : Site) : prefixCov F s L k z * p (x-point (L^k) z) = 0 := by
    by_cases hy : point (L^k) z ∈ Metric.closedBall (0:R3) 1
    · have ht : x-point (L^k) z ∉ tsupport p := by
        intro h
        linarith [norm_sub_norm_le x (point (L^k) z),mem_closedBall_zero_iff.mp hy,hp _ h]
      rw [image_eq_zero_of_notMem_tsupport ht,mul_zero]
    rw [prefix_outside hB hF hn hs hl k z hy,zero_mul]
  simp only [shift,he,tsum_zero,zero_div]

include hB hF hn hu hz hs hl in
lemma variance {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {f : ℕ → Test} {g : Test} (hf : Tendsto f atTop (𝓝 g))
    {D : Set R3} (hd : IsCompact D) (he : ∀ i, tsupport (f i) ⊆ D) :
    Tendsto (fun i => quadraticShift F s L (k i) (f i)) atTop
      (𝓝 (∫ x, g x * ∫ y, prefixLimit F u s y * g (x-y))) := by
  have hg : HasCompactSupport g := hd.of_isClosed_subset (isClosed_tsupport _)
    (support_limit hf hd he)
  let V (x : R3) := ∫ y, prefixLimit F u s y * g (x-y)
  have hV : Continuous V := (limit_smooth hB hF hn hu hz hs hl hg).continuous
  have ht := values hB hF hn hu hz hs hl hk hf hg
  refine moving_riemann (H := fun i => L^(k i))
    ((tendsto_pow_atTop_atTop_of_one_lt hl).comp hk) (g.continuous.mul hV) hg.mul_right
    (fun i z => f i (point (L^(k i)) z) * shift F s L (k i) (f i) (point (L^(k i)) z))
    hd ?_ ?_
  · intro i z hout
    rw [image_eq_zero_of_notMem_tsupport (show point (L^(k i)) z ∉ tsupport (f i)
      from fun h => hout (he i h)),zero_mul]
  intro j hj z x hx
  have h₁ : TendstoUniformly (fun i t => f (j i) t) g atTop :=
    fun d hd' => hj.eventually (tests hf d hd')
  have h₂ : TendstoUniformly (fun i => shift F s L (k (j i)) (f (j i))) V atTop :=
    fun d hd' => hj.eventually (ht d hd')
  exact (h₁.tendsto_comp g.continuous.continuousAt hx).mul
    (h₂.tendsto_comp hV.continuousAt hx)

end Wrap
end
end ConformalQFT.Lattice.Mesh
