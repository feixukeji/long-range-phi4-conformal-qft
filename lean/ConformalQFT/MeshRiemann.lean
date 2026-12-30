import ConformalQFT.MeshBlocks
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Riemann sums for fixed and varying data on the lattice. We integrate
step functions on half-open cubes in product coordinates and transfer the
limit to Euclidean volume. -/

namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set ConformalPhi4 Filter Topology

private abbrev Coords := Fin 3 → ℝ

private noncomputable def corner (H : ℕ) (x : Coords) : Site := fun i => ⌊x i * H⌋

private lemma corner_measurable (H : ℕ) : Measurable (corner H) := by
  unfold corner
  fun_prop

private lemma corner_eq {H : ℕ} (hH : 0 < H) (x : Coords) (z : Site) :
    corner H x = z ↔ ∀ i, x i ∈ Ico ((z i:ℝ)/H) ((z i:ℝ)/H + (H:ℝ)⁻¹) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [corner, Int.floor_eq_iff, mem_Ico, ← one_div, ← add_div, div_le_iff₀ hp, lt_div_iff₀ hp]

private lemma cube_measure {H : ℕ} (hH : 0 < H) (z : Site) :
    MeasureTheory.volume.real {x | corner H x = z} = ((H:ℝ)⁻¹)^3 := by
  have he : {x | corner H x = z} =
      univ.pi (fun i => Ico ((z i:ℝ)/H) ((z i:ℝ)/H + (H:ℝ)⁻¹)) := by
    ext x
    simp only [mem_ofPred_eq, corner_eq hH, Set.mem_pi, mem_univ, forall_const]
  rw [measureReal_def, he, volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.toReal_ofReal (by positivity : 0 ≤ (H:ℝ)⁻¹)]

private lemma corner_dist {H : ℕ} (hH : 0 < H) (x : Coords) :
    dist (point H (corner H x)).ofLp x ≤ (H:ℝ)⁻¹ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi := (corner_eq hH x (corner H x)).mp rfl i
  change ‖(H:ℝ)⁻¹ * (corner H x i : ℝ) - x i‖ ≤ _
  rw [Real.norm_eq_abs, ← div_eq_inv_mul, abs_of_nonpos (sub_nonpos.mpr hi.1), neg_sub]
  linarith [hi.2]

private lemma corner_tendsto {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (x : Coords) :
    Tendsto (fun n => point (H n) (corner (H n) x)) atTop (𝓝 (WithLp.toLp 2 x)) := by
  have hl : Tendsto (fun n => (point (H n) (corner (H n) x)).ofLp) atTop (𝓝 x) := by
    have ht : Tendsto (fun n => (H n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hH
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ht.inv_tendsto_atTop)
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with n hn using corner_dist hn x
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto x).comp hl

/-- Each fiber of `corner` contributes exactly one normalized summand. -/
private lemma integral_step {H : ℕ} (hH : 0 < H) (a : Site → ℝ)
    (hi : Integrable (fun x => a (corner H x))) :
    (∫ x, a (corner H x)) = (∑' z, a z) / (H:ℝ)^3 := by
  let A (z : Site) := {x | corner H x = z}
  have hm (z : Site) : MeasurableSet (A z) :=
    (corner_measurable H) (measurableSet_singleton z)
  have hd : Pairwise (fun z w => Disjoint (A z) (A w)) := by
    intro z w h
    exact Set.disjoint_left.mpr fun x (hz : corner H x = z) (hw : corner H x = w) =>
      h (hz.symm.trans hw)
  have hu : ⋃ z, A z = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨corner H x, rfl⟩
  have h := integral_iUnion hm hd hi.integrableOn
  rw [hu, setIntegral_univ] at h
  rw [h, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  calc
    _ = ∫ _x in A z, a z := setIntegral_congr_fun (hm z) fun x hx =>
      congrArg a (show corner H x = z from hx)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, show MeasureTheory.volume.real (A z) = _ from
        cube_measure hH z, inv_pow, div_eq_inv_mul]

/-- Compactness rules out arbitrarily late violations of a common bound:
the offending sites would have a convergent subsequence. -/
private lemma eventual_bound {H : ℕ → ℕ} {f : R3 → ℝ} (hc : Continuous f)
    (hf : HasCompactSupport f) (g : ℕ → Site → ℝ) {K : Set R3} (hK : IsCompact K)
    (hs : ∀ n z, point (H n) z ∉ K → g n z = 0)
    (hg : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (z : ℕ → Site) (x : R3),
      Tendsto (fun i => point (H (k i)) (z i)) atTop (𝓝 x) →
        Tendsto (fun i => g (k i) (z i)) atTop (𝓝 (f x))) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z, ‖g n z‖ ≤ M := by
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous hc
  have hpos : 0 ≤ C + 1 := add_nonneg ((norm_nonneg _).trans (hC 0)) zero_le_one
  refine ⟨C+1, ?_⟩
  rw [eventually_atTop]
  by_contra! h
  choose k hk hb using h
  choose z hz using hb
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hmem (i : ℕ) : point (H (k i)) (z i) ∈ K := by
    by_contra hi
    have := hz i
    rw [hs _ _ hi, norm_zero] at this
    exact (not_lt.mpr hpos) this
  obtain ⟨x,_,φ,hφ,hx⟩ := hK.tendsto_subseq hmem
  have hl := (hg (k ∘ φ) (ht.comp hφ.tendsto_atTop) (z ∘ φ) x hx).norm
  have hle : C+1 ≤ ‖f x‖ := ge_of_tendsto' hl fun i => (hz (φ i)).le
  linarith [hC x]

/-- Convergence along every converging sequence of mesh points suffices
for convergence of the sums when the data have a common compact support. -/
theorem moving_riemann {H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    {f : R3 → ℝ} (hc : Continuous f) (hf : HasCompactSupport f)
    (g : ℕ → Site → ℝ) {K : Set R3} (hK : IsCompact K) (hs : ∀ n z, point (H n) z ∉ K → g n z = 0)
    (hg : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (z : ℕ → Site) (x : R3),
      Tendsto (fun i => point (H (k i)) (z i)) atTop (𝓝 x) → Tendsto (fun i => g (k i) (z i)) atTop (𝓝 (f x))) :
    Tendsto (fun n => (∑' z, g n z) / (H n:ℝ)^3) atTop (𝓝 (∫ x, f x)) := by
  let F (n : ℕ) (x : Coords) := g n (corner (H n) x)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) MeasureTheory.volume :=
    ((measurable_of_countable (g n)).comp (corner_measurable (H n))).aestronglyMeasurable
  obtain ⟨M,hM⟩ := eventual_bound hc hf g hK hs hg
  obtain ⟨R,hR⟩ := (hK.image (PiLp.continuous_ofLp 2 _)).isBounded.exists_norm_le
  let A := Metric.closedBall (0 : Coords) (R+1)
  let B := A.indicator (fun _ => M)
  have hi : Integrable B := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hp := hH.eventually (eventually_gt_atTop 0)
  have hb : ∀ᶠ n in atTop, ∀ᵐ x, ‖F n x‖ ≤ B x := by
    filter_upwards [hp, hM] with n hn hmn
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ A
    · rw [show B x = M from indicator_of_mem hx _]
      exact hmn _
    have hnot : point (H n) (corner (H n) x) ∉ K := by
      intro hmem
      have hr := hR _ (mem_image_of_mem _ hmem)
      have hd := (corner_dist hn x).trans (inv_le_one_of_one_le₀
        (by exact_mod_cast (show 1 ≤ H n from hn)))
      apply hx
      rw [Metric.mem_closedBall, dist_comm]
      refine (dist_triangle _ (point (H n) (corner (H n) x)).ofLp _).trans (add_le_add ?_ hd)
      rwa [dist_zero_left]
    rw [show B x = 0 from indicator_of_notMem hx _, show F n x = 0 from hs _ _ hnot, norm_zero]
  have hl (x : Coords) : Tendsto (fun n => F n x) atTop (𝓝 (f (WithLp.toLp 2 x))) :=
    hg id tendsto_id (fun n => corner (H n) x) _ (corner_tendsto hH x)
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 Coords).measurableEmbedding f]
  refine (tendsto_integral_filter_of_dominated_convergence (F := F) B
    (Eventually.of_forall hm) hb hi (ae_of_all _ hl)).congr' ?_
  filter_upwards [hp, hb] with n hn hbn using integral_step hn (g n) (hi.mono' (hm n) hbn)

/-- Riemann sums on the mesh of spacing `H⁻¹` converge to the volume integral. -/
theorem mesh_riemann (f : R3 → ℝ) (hc : Continuous f) (hf : HasCompactSupport f) :
    Tendsto (fun H : ℕ => (∑' z : Site, f (point H z)) / (H:ℝ)^3) atTop (𝓝 (∫ x, f x)) := by
  refine moving_riemann (H := id) tendsto_id hc hf (fun n z => f (point n z))
    (K := tsupport f) hf (fun _ _ h => image_eq_zero_of_notMem_tsupport h) ?_
  exact fun _ _ _ x hx => (hc.tendsto x).comp hx

end ConformalQFT.Lattice.Mesh
