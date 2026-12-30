import ConformalQFT.MeshWeighted

/-! Convergence of sections of the regular power differences. A row is
the union of the cells in the section, even at a block boundary. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap Real
open private finite_fibres from ConformalQFT.MeshCells
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false

variable {W : Finset Blk} {L H i : ℕ}

lemma row_on_cells (ho : Odd H) (hw : ∀ a ∈ W, a.lev = i) (x : E3) (v : Site → ℝ) :
    rowIntegral H i v W (nearest H x) =
      ∫ y in {y | (x,y) ∈ tX W}, v (nearest H x - nearest H y) := by
  have h := finite_fibres (MeasureTheory.volume : Measure E3)
    (rowSites H i W (nearest H x)) (nearest H) (fun z => (v (nearest H x-z):ℂ))
    (cell_meas _) (cell_volume ho.pos) (by positivity)
  have hs : {y | nearest H y ∈ rowSites H i W (nearest H x)} = {y | (x,y) ∈ tX W} :=
    Set.ext fun y => (row_mem ho).trans (nearest_pairs ho hw (x,y))
  apply Complex.ofReal_injective
  rw [rowIntegral,← integral_complex_ofReal,← hs,h,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_inv,inv_pow,div_eq_inv_mul]

lemma section_finite (W : Finset Blk) (x : E3) :
    IsFiniteMeasure ((MeasureTheory.volume : Measure E3).restrict {y | (x,y) ∈ tX W}) := by
  have hs : {y | (x,y) ∈ tX W} ⊆ cbU W := by
    rintro y ⟨_,_,b,hb,_,hy,_⟩
    exact Set.mem_biUnion hb hy
  exact isFiniteMeasure_restrict.mpr ((measure_mono hs).trans_lt
    ((cbU_vol W).trans_lt (ENNReal.natCast_lt_top W.card))).ne

variable {F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (ho : Odd L) (hl : 1 < (L:ℝ))

include he hl in
lemma added_snap (j : ℕ) (x y : E3) :
    Tendsto (fun k => added F s L k j (nearest (L^(k+1)) x - nearest (L^(k+1)) y))
      atTop (𝓝 (covariancePower L ((3-2*s)/2) (continuumCov F s) j (x-y))) := by
  let z (k : ℕ) := nearest (L^(k+1)) x - nearest (L^(k+1)) y
  have ht := tendsto_add_atTop_nat 1
  have hH := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < L by exact_mod_cast hl)).comp ht
  have hs : s ∈ Icc (3/4:ℝ) (4/5) := ⟨he.1.le,he.2⟩
  have hm : Tendsto (fun k => siteAt L (k+1) (z k)) atTop (𝓝 (DCutoff.euclid (x-y))) := by
    simp only [siteAt_eq,z,point_sub]
    exact (DCutoff.euclid.continuous.tendsto _).comp ((snap_limit hH x).sub (snap_limit hH y))
  have hm' : Tendsto (fun k => siteAt L k (z k)) atTop (𝓝 (DCutoff.euclid ((L:ℝ) • (x-y)))) := by
    rw [map_smul]
    refine (tendsto_const_nhds.smul hm).congr fun k => ?_
    simpa only [pow_one,Nat.add_sub_cancel] using
      (site_shift hl (show 1 ≤ k+1 by omega) (z k)).symm
  exact (((covariance_limit F hs hl tendsto_id hm').const_mul
    ((L:ℝ)^(2*((3-2*s)/2)))).pow j).sub ((covariance_limit F hs hl ht hm).pow j)

include hn he hl in
lemma added_uniform (j : ℕ) : ∃ C : ℝ, ∀ k z, ‖added F s L k j z‖ ≤ C := by
  obtain ⟨A,hA,H⟩ := low_estimates hn
  have h (k z) := (H s he L hl.le k z).1
  let t := (L:ℝ)^(2*((3-2*s)/2))
  refine ⟨(‖t‖*A)^j+A^j,fun k z => ?_⟩
  unfold added
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_pow,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (h k z) (norm_nonneg t)) j
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h (k+1) z) j

include hn he ho hl in
theorem row_limit (hw : ∀ a ∈ W, a.lev = i) (j : ℕ) (x : E3) :
    Tendsto (fun k => rowIntegral (L^k*L) i (added F s L k j) W (nearest (L^k*L) x))
      atTop (𝓝 (covarianceSection L ((3-2*s)/2) (continuumCov F s) j W x)) := by
  obtain ⟨C,hC⟩ := added_uniform hn he hl j
  let f (k : ℕ) (y : E3) := added F s L k j (nearest (L^(k+1)) x - nearest (L^(k+1)) y)
  have hm (k) : Measurable (f k) := (measurable_of_countable
    (fun z => added F s L k j (nearest (L^(k+1)) x - z))).comp (nearest_meas _)
  have := section_finite W x
  simp only [← pow_succ,fun k => row_on_cells (ho.pow (n := k+1)) hw x,covarianceSection]
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => (hm k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun _ => hC k _) (Eventually.of_forall (added_snap he hl j x))

lemma block_compact {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {N : ℕ → ℕ} (hN : ∀ n, Odd (N n)) (a : Blk) (f : ℕ → Site → E) (g : E3 → E)
    (h : ∀ x ∈ cb a, Tendsto (fun n => f n (nearest (N n) x)) atTop (𝓝 (g x)))
    {C : ℝ} (hb : ∀ᶠ n in atTop, ∀ x ∈ cb a, ‖f n (nearest (N n) x)‖ ≤ C)
    {P : E → ℂ} (hp : Continuous P) :
    Tendsto (fun n => (∑ z ∈ sites (N n) a.pos, P (f n z)) / (N n:ℂ)^3)
      atTop (𝓝 (∫ x in cb a, P (g x))) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) C).exists_bound_of_continuousOn hp.continuousOn
  let F := fun n x => P (f n (nearest (N n) x))
  have hm (n) : Measurable (F n) := (measurable_of_countable (fun z => P (f n z))).comp
    (nearest_meas _)
  have hd : ∀ᶠ n in atTop, ∀ᵐ x ∂(MeasureTheory.volume.restrict (cb a)), ‖F n x‖ ≤ M := by
    filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem (cb_meas a)] with x hx
    exact hM _ (mem_closedBall_zero_iff.mpr (hn x hx))
  have ht : ∀ᵐ x ∂(MeasureTheory.volume.restrict (cb a)),
      Tendsto (fun n => F n x) atTop (𝓝 (P (g x))) := by
    filter_upwards [ae_restrict_mem (cb_meas a)] with x hx
    exact (hp.tendsto _).comp (h x hx)
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun n => (hm n).aestronglyMeasurable) hd (integrable_const _) ht).congr
      fun n => ?_
  exact (block_sum (hN n) a (fun z => P (f n z))).symm

end
end ConformalQFT.Lattice.Mesh
