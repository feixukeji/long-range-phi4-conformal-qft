import ConformalQFT.MeshCellLimit

/-! The second-order activity at a fixed support converges along moving
fields. The representative of the continuum weighted kernel matters
only almost everywhere in the difference of the two coordinates. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
set_option Elab.async false

def limitingKernel (F : ℝ → ℝ) (s : ℝ) (u : R3 → ℝ) (p : Fin 3) (x : R3) : ℂ :=
  (↑((uncut s u x)^(p.val+1) - (low F s x)^(p.val+1)) : ℂ)

def RepresentsKernel (F : ℝ → ℝ) (s : ℝ) (u : R3 → ℝ) (w : WeightedKernels) :=
  ∀ p, w.rep p =ᵐ[MeasureTheory.volume] limitingKernel F s u p

lemma kernel_pair_ae {F : ℝ → ℝ} {s : ℝ} {u : R3 → ℝ} {w : WeightedKernels}
    (hw : RepresentsKernel F s u w) :
    ∀ᵐ z : E3 × E3, ∀ p, w.rep p (DCutoff.euclid (z.1-z.2)) =
      limitingKernel F s u p (DCutoff.euclid (z.1-z.2)) := by
  have hs : Measure.QuasiMeasurePreserving QEstimate.delta MeasureTheory.volume
      MeasureTheory.volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (MeasureTheory.volume : Measure E3)
        MeasureTheory.volume).quasiMeasurePreserving
  exact ae_all_iff.mpr fun p =>
    ((PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hs).ae (hw p)

private def pairTest (p : ℝ × ℝ × ℝ × ℝ × (Fin 3 → ℂ)) : ℂ :=
  8 * p.2.2.2.2 0 * (W33 p.1 p.2.1 p.2.2.1 p.2.2.2.1 : ℂ) -
    18 * p.2.2.2.2 1 * (W22 p.1 p.2.1 p.2.2.1 p.2.2.2.1 : ℂ) -
    24 * p.2.2.2.2 2 * (W11 p.1 p.2.1 p.2.2.1 p.2.2.2.1 : ℂ)

private lemma pairTest_cont : Continuous pairTest := by
  have h₁ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => W33 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold W33; fun_prop
  have h₂ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => W22 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold W22; fun_prop
  have h₃ : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => W11 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold W11; fun_prop
  let u := fun p : ℝ × ℝ × ℝ × ℝ × (Fin 3 → ℂ) => (p.1,p.2.1,p.2.2.1,p.2.2.2.1)
  have hu : Continuous u := by unfold u; fun_prop
  have hw (j : Fin 3) : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × (Fin 3 → ℂ) => p.2.2.2.2 j) :=
    (continuous_apply j).comp continuous_snd.snd.snd.snd
  unfold pairTest
  exact (((continuous_const.mul (hw 0)).mul
    (Complex.continuous_ofReal.comp (h₁.comp hu))).sub
    ((continuous_const.mul (hw 1)).mul
      (Complex.continuous_ofReal.comp (h₂.comp hu)))).sub
    ((continuous_const.mul (hw 2)).mul
      (Complex.continuous_ofReal.comp (h₃.comp hu)))

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {s : ℝ} (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) {L j : ℕ} (ho : Odd L) (hl : 1 < (L:ℝ))
    {w : WeightedKernels} (hw : RepresentsKernel F s u w) {X : Finset Blk}

def atPair (C : E3 → ℝ) (w : WeightedKernels) (φ : Patch X) (z : E3 × E3) :=
  pairTest (fieldValue φ z.1,fieldValue φ z.2,C 0,C (z.1-z.2),
    fun p => w.rep p (DCutoff.euclid (z.1-z.2)))

include hB hF hn hu hz he ho hl hw in
lemma pair_ae_limit (hx : IsPoly L j X) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {φ : ℕ → Patch X} {ψ : Patch X} (hφ : Tendsto φ atTop (𝓝 ψ)) :
    ∀ᵐ z ∂((MeasureTheory.volume : Measure (E3 × E3)).restrict (tX X)),
    Tendsto (fun i => pairValue (L^(k i)) (orbitKernel F s L (k i))
      (Shell.covariance F s ((3-2*s)/2) L (k i)) (φ i) (nearestPair (L^(k i)) z))
      atTop (𝓝 (atPair (continuumCov F s).C w ψ z)) := by
  have hH : Tendsto (fun i => L^(k i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < L by exact_mod_cast hl)).comp hk
  have hodd (i) : Odd (L^(k i)) := ho.pow
  filter_upwards [ae_restrict_mem (tX_meas X),ae_restrict_of_ae (kernel_pair_ae hw),
    ae_restrict_of_ae Flow.ae_ne] with z hZ hw' hne
  obtain ⟨a,ha,b,hb,h₁,h₂,_⟩ := hZ
  have hv := snapped_read hodd hH hφ hx ⟨a,ha⟩ h₁
  have hv' := snapped_read hodd hH hφ hx ⟨b,hb⟩ h₂
  let d (i : ℕ) := nearest (L^(k i)) z.1 - nearest (L^(k i)) z.2
  let x := DCutoff.euclid (z.1-z.2)
  have hx' : x ≠ 0 := by
    intro h
    have hz' : z.1-z.2 = 0 := DCutoff.euclid.injective (h.trans (map_zero DCutoff.euclid).symm)
    exact hne 0 (by rw [hz']; rfl)
  have hd : Tendsto (fun i => siteAt L (k i) (d i)) atTop (𝓝 x) := by
    simp only [siteAt_eq,d,point_sub]
    exact (DCutoff.euclid.continuous.tendsto _).comp
      ((snap_limit hH z.1).sub (snap_limit hH z.2))
  have hW : Tendsto (fun i p => orbitKernel F s L (k i) p (d i)) atTop
      (𝓝 (fun p => w.rep p x)) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    rw [show w.rep p x = _ from hw' p]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (accumulated_limit hB hF hn hu hz he hl hk hd hx' (p.val+1))
  have hc := covariance_limit F ⟨he.1.le,he.2⟩ hl hk hd
  have ht := hv.prodMk_nhds (hv'.prodMk_nhds ((zero_limit F he hl hk).prodMk_nhds
    (hc.prodMk_nhds hW)))
  have hlim := (pairTest_cont.tendsto _).comp ht
  exact hlim

include hB hF hn hu hz he ho hl hw in
theorem q_seq (hx : IsPoly L j X) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {φ : ℕ → Patch X} {ψ : Patch X} (hφ : Tendsto φ atTop (𝓝 ψ)) {g : ℕ → ℂ} {g' : ℂ}
    (hg : Tendsto g atTop (𝓝 g')) :
    Tendsto (fun i => meshQ (L^(k i)) L j (g i) (Shell.covariance F s ((3-2*s)/2) L (k i))
      (orbitKernel F s L (k i)) (φ i)) atTop (𝓝 (localQ L j g' (continuumCov F s).C w ψ)) := by
  obtain ⟨D,hD,H⟩ := uniform_control hB hF hn
  let A := max D 1
  obtain ⟨R,hR,hφ'⟩ := direction_bounded hφ
  let f (i : ℕ) := pairValue (L^(k i)) (orbitKernel F s L (k i))
    (Shell.covariance F s ((3-2*s)/2) L (k i)) (φ i)
  let a := QEstimate.base 0 A ^ 100 * R^6
  let μ := (MeasureTheory.volume : Measure (E3 × E3)).restrict (tX X)
  have hm (i) : AEStronglyMeasurable (fun p => f i (nearestPair (L^(k i)) p)) μ :=
    ((measurable_of_countable (f i)).comp (((nearest_meas _).comp measurable_fst).prodMk
      ((nearest_meas _).comp measurable_snd))).aestronglyMeasurable
  have hb : ∀ᶠ i in atTop, ∀ᵐ p ∂μ, ‖f i (nearestPair (L^(k i)) p)‖ ≤ envelope p * a := by
    filter_upwards [hφ'] with i hi
    obtain ⟨_,h₁,h₂,_⟩ := H s he L ho.pos (k i)
    have hd : D ≤ A := le_max_left ..
    exact spread_bound (H := L^(k i)) ho.pow ho.pos hx (le_max_right ..)
      (Contour.kernel_mono h₁ hd) (fun z => ⟨(h₂ z).1.trans hd,(h₂ z).2.trans
        (mul_le_mul_of_nonneg_right hd (sq_nonneg _))⟩) hR (φ i) hi
  have hi : Integrable (fun p => envelope p*a) μ := (envelope_int X).mul_const _
  have ht := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm) hb hi
    (pair_ae_limit hB hF hn hu hz he ho hl hw hx hk hφ)
  rw [localQ,if_pos hx]
  refine ((hg.pow 2).mul ht).congr fun i => ?_
  rw [meshQ,if_pos hx,mul_div_assoc,pair_sum ho.pow hx.2]

lemma extend_seq {ι Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {l : Filter ι} {k : ι → ℕ} (hk : Tendsto k l atTop)
    {y : ι → Y} {x : Y} (hy : Tendsto y l (𝓝 x)) (F : ℕ → Y → ℂ) (a : ℂ)
    (hf : ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
      ∀ z : ℕ → Y, Tendsto z atTop (𝓝 x) → Tendsto (fun i => F (N i) (z i)) atTop (𝓝 a)) :
    Tendsto (fun i => F (k i) (y i)) l (𝓝 a) := by
  have ht : Tendsto (Function.uncurry F) (atTop ×ˢ 𝓝 x) (𝓝 a) :=
    tendsto_of_seq_tendsto fun z hz => hf _ hz.fst _ hz.snd
  exact ht.comp (hk.prodMk hy)

include hB hF hn hu hz he ho hl hw in
theorem q_limit {ι : Type} {l : Filter ι} (hx : IsPoly L j X)
    {k : ι → ℕ} (hk : Tendsto k l atTop)
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ)) {g : ι → ℂ} {g' : ℂ}
    (hg : Tendsto g l (𝓝 g')) :
    Tendsto (fun i => meshQ (L^(k i)) L j (g i) (Shell.covariance F s ((3-2*s)/2) L (k i))
      (orbitKernel F s L (k i)) (φ i)) l (𝓝 (localQ L j g' (continuumCov F s).C w ψ)) := by
  refine extend_seq hk (hφ.prodMk_nhds hg) (fun n p => meshQ (L^n) L j p.2
    (Shell.covariance F s ((3-2*s)/2) L n) (orbitKernel F s L n) p.1) _ ?_
  intro N hN z hZ
  exact q_seq hB hF hn hu hz he ho hl hw hx hN hZ.fst_nhds hZ.snd_nhds

end
end ConformalQFT.Lattice.Mesh
