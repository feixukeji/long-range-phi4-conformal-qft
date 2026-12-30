import ConformalPhi4.Volume.Actual

/-! Local measurability of the full Sobolev restriction with respect to
the values of a smooth field in the open cubes. -/
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {S : Set R3} {l : Blk} {Y : Finset Blk}
  {α : Type*} [MeasurableSpace α] {f : α → Sm}

def Reads (l : Blk) (f : α → Sm) := ∀ y ∈ cubeInterior l,
  Measurable fun u => (f u:E3 → ℝ) y

lemma Reads.partial (hf : Reads l f) (ν : Fin 3) :
    Reads l (fun u => pd ν (f u)) := by
  intro y hy
  let s (n : ℕ) := 1/((n:ℝ)+1)
  let z := fun n => y + s n • Pi.single ν (1:ℝ)
  have hs : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show (0:ℝ) < s n by unfold s; positivity).ne'⟩
  have hz : Tendsto z atTop (𝓝 y) := by
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds (x := y)).add (hs.mono_right nhdsWithin_le_nhds |>.smul
        (tendsto_const_nhds (x := Pi.single ν (1:ℝ))))
  let q := fun n u => if z n ∈ cubeInterior l then
    (s n)⁻¹ * ((f u:E3 → ℝ) (z n) - (f u:E3 → ℝ) y) else 0
  have hq (n) : Measurable (q n) := by
    by_cases h : z n ∈ cubeInterior l
    · simp only [q,if_pos h]; exact measurable_const.mul ((hf _ h).sub (hf _ hy))
    simp only [q,if_neg h]; exact measurable_const
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.mpr fun u => ?_)
  have h := (sm_diff (f u) y).hasFDerivAt.hasLineDerivAt (Pi.single ν (1:ℝ))
  refine ((hasLineDerivAt_iff_tendsto_slope_zero.mp h).comp hs).congr' ?_
  filter_upwards [hz.eventually ((cubeInterior_open l).eventually_mem hy)] with n hn
  simp only [q,if_pos hn,Function.comp_apply,smul_eq_mul,z]

lemma Reads.power (hf : Reads l f) (ν : Fin 3) (n : ℕ) :
    Reads l (fun u => ((pd ν : Module.End ℝ Sm) ^ n) (f u)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [pow_succ']
    exact ih.partial ν

lemma Reads.jet (hf : Reads l f) (b : MultiIndex) : Reads l (fun u => pa b (f u)) :=
  ((hf.power 2 (b 2)).power 1 (b 1)).power 0 (b 0)

local instance (x : Blk) : MeasurableSpace (BlockL2 x) := borel _
local instance (x : Blk) : BorelSpace (BlockL2 x) := ⟨rfl⟩

lemma Reads.distance (hf : Reads l f) (v : BlockL2 l) :
    Measurable fun u => dist (smoothL2 l (f u)) v := by
  let J := cubeInterior l
  let μ : Measure J := Measure.comap Subtype.val volume
  have hm : MeasurableSet J := (cubeInterior_open l).measurableSet
  have : IsFiniteMeasure μ := by
    have : IsFiniteMeasure ((volume : Measure E3).restrict J) :=
      isFiniteMeasure_restrict.mpr (by
        exact ne_top_of_le_ne_top (by rw [cb_vol]; simp) (measure_mono (cubeInterior_subset_cb l)))
    have he : μ = Measure.comap (Subtype.val : J → E3) (volume.restrict J) := by
      rw [(MeasurableEmbedding.subtype_coe hm).comap_restrict,
        show (Subtype.val : J → E3) ⁻¹' J = Set.univ from
          Set.eq_univ_of_forall fun x => x.property,Measure.restrict_univ]
    rw [he]; infer_instance
  have hu : Measurable (fun p : α × J => (f p.1:E3 → ℝ) p.2.val) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun y : J => fun u : α => (f u:E3 → ℝ) y.val)
      (fun u => (sm_cont (f u)).comp continuous_subtype_val)
      (fun y => hf _ y.property)).comp measurable_swap
  have hv : Measurable (fun p : α × J => v p.2.val) :=
    (Lp.stronglyMeasurable v).measurable.comp (measurable_subtype_coe.comp measurable_snd)
  have hd (u) : dist (smoothL2 l (f u)) v =
      √(∫ y : J, ((f u:E3 → ℝ) y.val - v y.val)^2 ∂μ) := by
    rw [integral_subtype_comap (μ := volume) hm (fun y => ((f u:E3 → ℝ) y - v y)^2),
      restrict_cubeInterior,dist_eq_norm,← Real.sqrt_sq (norm_nonneg (smoothL2 l (f u) - v)),
      ← real_inner_self_eq_norm_sq,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [smoothL2_ae l (f u),Lp.coeFn_sub (smoothL2 l (f u)) v] with y hf' hs
    simp only [hs,Pi.sub_apply,hf',real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  simp_rw [hd]
  exact (((hu.sub hv).pow_const 2).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sqrt

theorem Reads.block (hf : Reads l f) : Measurable fun u => smoothL2 l (f u) := by
  let : SecondCountableTopology (BlockL2 l) := Lp.SecondCountableTopology
  let T : Set (Set (BlockL2 l)) := {U | ∃ v r, U = Metric.ball v r}
  have ht : TopologicalSpace.IsTopologicalBasis T := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨v,r,rfl⟩; exact Metric.isOpen_ball
    · intro v U hu hU
      obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU v hu
      exact ⟨_,⟨v,r,rfl⟩,Metric.mem_ball_self hr,hs⟩
  change @Measurable _ _ _ (borel _) _
  rw [ht.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro U ⟨v,r,rfl⟩
  exact hf.distance v measurableSet_Iio

theorem restrict_meas {σ : ℕ} (hσ : 2 ≤ σ) (hf : ∀ l ∈ Y, Reads l f) :
    Measurable fun u => restrictSmooth σ hσ Y (f u) := by
  apply Measurable.subtype_mk
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro x
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro b
  exact ((hf x.val x.property).jet b.val).block

theorem local_activity {σ : ℕ} {hσ : 2 ≤ σ} {k : BMS.Field σ hσ Y → ℂ} (hk : Regular k)
    (hs : ∀ l ∈ Y, ∀ y ∈ cb l, euclid y ∈ S) (ψ : Sm) :
    Measurable[MeasurableSpace.comap (observe S) inferInstance]
      (fun ζ => k (restrictSmooth σ hσ Y (ψ+ζ))) := by
  let : MeasurableSpace Sm := MeasurableSpace.comap (observe S) inferInstance
  let (x : Blk) : SecondCountableTopology (BlockL2 x) := Lp.SecondCountableTopology
  obtain ⟨K,rfl⟩ := hk
  have hm : Measurable (observe S) := Measurable.of_comap_le le_rfl
  refine K.smooth.continuous.measurable.comp (restrict_meas hσ (f := fun ζ => ψ+ζ) ?_)
  intro l hl y hy
  exact measurable_const.add ((measurable_pi_apply
    (⟨euclid y,hs _ hl _ (cubeInterior_subset_cb _ hy)⟩ : S)).comp hm)

end
end ConformalPhi4.Volume
