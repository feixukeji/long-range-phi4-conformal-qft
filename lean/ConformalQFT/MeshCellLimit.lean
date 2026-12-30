import ConformalQFT.MeshCellBound
import ConformalQFT.WeakCouplings

/-! Joint convergence of mesh traces, the potential and the ordered
pair activity. The diagonal may have positive counting measure at
every depth; the integrable bound applies to its full cells. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5600
set_option Elab.async false

variable {ι : Type} {l : Filter ι} {X : Finset Blk} {L j : ℕ}

lemma trace_limit (a : X) (m : {m // m ∈ mi 2}) {φ : ι → Patch X} {ψ : Patch X}
    (hφ : Tendsto φ l (𝓝 ψ)) {y : ι → E3} {x : E3} (hx : x ∈ Flow.FC.cube a.val.pos)
    (hy : Tendsto y l (𝓝 x)) (hmem : ∀ᶠ i in l, y i ∈ Flow.FC.cube a.val.pos) :
    Tendsto (fun i => fieldTrace (φ i) a m (y i)) l (𝓝 (fieldTrace ψ a m x)) := by
  obtain ⟨D,hD,hq⟩ := trace_bound_uniform (X := X) (hσ := (by decide : 2 ≤ 6)) (by decide)
  have hf := (((fieldHasTraces ψ).1 a m).1 x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hy,hmem⟩)
  refine hf.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g := fun i => D * ‖φ i - ψ‖) ?_ ?_)
  · filter_upwards [hmem] with i hi
    rw [Function.comp_apply,dist_comm,Real.dist_eq]
    have he : fieldTrace (φ i - ψ) a m (y i) =
        fieldTrace (φ i) a m (y i) - fieldTrace ψ a m (y i) :=
      congrArg (fun f : C(↥(Flow.FC.cube a.val.pos),ℝ) => f ⟨y i,hi⟩)
        (map_sub (traceL a m) (φ i) ψ)
    rw [← he]
    exact (trace_le_direction _ a m hi).trans (hq _)
  · simpa only [sub_self,norm_zero,mul_zero] using (hφ.sub_const ψ).norm.const_mul D

lemma direction_bounded {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ)) :
    ∃ R ≥ (1:ℝ), ∀ᶠ i in l, directionNorm 6 (by decide) X (φ i) ≤ R := by
  obtain ⟨D,hD,hq⟩ := trace_bound_uniform (X := X) (hσ := (by decide : 2 ≤ 6)) (by decide)
  refine ⟨max 1 (D*(‖ψ‖+1)),le_max_left ..,?_⟩
  filter_upwards [hφ.norm.eventually_le_const (by linarith : ‖ψ‖ < ‖ψ‖+1)] with i hi
  exact (hq _).trans ((mul_le_mul_of_nonneg_left hi hD).trans (le_max_right ..))

lemma snapped_read {H : ι → ℕ} (ho : ∀ i, Odd (H i)) (hH : Tendsto H l atTop)
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ))
    (hp : IsPoly L j X) (a : X) {x : E3} (hx : x ∈ cb a.val) :
    Tendsto (fun i => readSite (H i) (φ i) (nearest (H i) x)) l (𝓝 (fieldValue ψ x)) := by
  rw [QEstimate.inside hp a hx]
  refine (trace_limit a _ hφ (cb_sub_cube hx) (snap_limit hH x)
    (Eventually.of_forall fun i => cb_sub_cube (snap_mem (ho i) hx))).congr fun i => ?_
  exact (QEstimate.inside hp a (snap_mem (ho i) hx) _).symm

lemma potential_seq {H : ℕ → ℕ} (ho : ∀ i, Odd (H i)) (hH : Tendsto H atTop atTop)
    {φ : ℕ → Patch X} {ψ : Patch X} (hφ : Tendsto φ atTop (𝓝 ψ))
    {g m : ℕ → ℂ} {b : ℕ → ℝ} {g' m' : ℂ} {b' : ℝ}
    (hg : Tendsto g atTop (𝓝 g')) (hm : Tendsto m atTop (𝓝 m')) (hb : Tendsto b atTop (𝓝 b')) :
    Tendsto (fun i => meshPotential (H i) ∅ (g i) (m i) (b i) (φ i)) atTop
      (𝓝 (BMS.potential univ g' m' b' ψ)) := by
  obtain ⟨R,hR,hφ'⟩ := direction_bounded hφ
  let A := fun p : ℂ × ℂ × ℝ × ℝ => onsite p.1 p.2.1 p.2.2.1 p.2.2.2
  have hA : Continuous A := by unfold A onsite wick2 wick4; fun_prop
  let D := Metric.closedBall (g',m',b') 1 ×ˢ Icc (-R) R
  have hD : IsCompact D := (isCompact_closedBall _ _).prod isCompact_Icc
  let J (p : (ℂ × ℂ × ℝ) × ℝ) := A (p.1.1,p.1.2.1,p.1.2.2,p.2)
  have hJ : Continuous J := by unfold J; fun_prop
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn hJ.continuousOn
  have hparam := (hg.prodMk_nhds (hm.prodMk_nhds hb))
  simp only [meshPotential,sampleSet,Finset.sdiff_empty,BMS.potential,univ_inter]
  refine tendsto_finsetSum _ fun a _ => ?_
  let f (i : ℕ) (z : Site) := onsite (g i) (m i) (b i) (sampleValue (H i) (φ i) a z)
  have ht : ∀ᵐ x ∂(MeasureTheory.volume.restrict (cb a.val)),
      Tendsto (fun i => f i (nearest (H i) x)) atTop
        (𝓝 (onsite g' m' b' (fieldTrace ψ a (zeroIndex 2) x))) := by
    filter_upwards [ae_restrict_mem (cb_meas a.val)] with x hx
    have hv := trace_limit a (zeroIndex 2) hφ (cb_sub_cube hx) (snap_limit hH x)
      (Eventually.of_forall fun i => cb_sub_cube (snap_mem (ho i) hx))
    exact (hJ.tendsto _).comp (hparam.prodMk_nhds hv)
  have hdom : ∀ᶠ i in atTop, ∀ᵐ x ∂(MeasureTheory.volume.restrict (cb a.val)),
      ‖f i (nearest (H i) x)‖ ≤ M := by
    filter_upwards [hφ',hparam (Metric.closedBall_mem_nhds _ zero_lt_one)] with i hi hi'
    filter_upwards [ae_restrict_mem (cb_meas a.val)] with x hx
    exact hM ((g i,m i,b i),sampleValue (H i) (φ i) a (nearest (H i) x))
      ⟨hi',abs_le.mp ((trace_le_direction _ _ _ (cb_sub_cube (snap_mem (ho i) hx))).trans hi)⟩
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun i x => f i (nearest (H i) x))
    (fun _ => M) (Eventually.of_forall fun i =>
      ((measurable_of_countable (f i)).comp (nearest_meas (H i))).aestronglyMeasurable)
    hdom (integrable_const _) ht).congr fun i => ?_
  exact (block_sum (ho i) a.val (f i)).symm

lemma extend_odd {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {H : ι → ℕ} (ho : ∀ i, Odd (H i)) (hH : Tendsto H l atTop)
    {y : ι → Y} {x : Y} (hy : Tendsto y l (𝓝 x)) (F : ℕ → Y → ℂ) (a : ℂ)
    (hf : ∀ (N : ℕ → ℕ), (∀ i, Odd (N i)) → Tendsto N atTop atTop →
      ∀ z : ℕ → Y, Tendsto z atTop (𝓝 x) → Tendsto (fun i => F (N i) (z i)) atTop (𝓝 a)) :
    Tendsto (fun i => F (H i) (y i)) l (𝓝 a) := by
  have hh : Tendsto H l (atTop ⊓ 𝓟 {n | Odd n}) :=
    tendsto_inf.mpr ⟨hH,tendsto_principal.mpr (Eventually.of_forall ho)⟩
  have h : Tendsto (Function.uncurry F) ((atTop ⊓ 𝓟 {n | Odd n}) ×ˢ 𝓝 x) (𝓝 a) := by
    refine tendsto_of_seq_tendsto fun z hz => ?_
    obtain ⟨h₁,h₂⟩ := tendsto_inf.mp hz.fst
    have h₃ := tendsto_principal.mp h₂
    let A (i) := if Odd (z i).1 then (z i).1 else 1
    have he : A =ᶠ[atTop] (fun i => (z i).1) := h₃.mono fun i hi => if_pos hi
    have ha (i) : Odd (A i) := by unfold A; split <;> first | assumption | exact odd_one
    refine (hf A ha (h₁.congr' he.symm) _ hz.snd).congr' ?_
    filter_upwards [he] with i hi
    simp only [Function.uncurry,Function.comp_apply,hi]
  exact h.comp (hh.prodMk hy)

lemma potential_limit {H : ι → ℕ} (ho : ∀ i, Odd (H i)) (hH : Tendsto H l atTop)
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ))
    {g m : ι → ℂ} {b : ι → ℝ} {g' m' : ℂ} {b' : ℝ}
    (hg : Tendsto g l (𝓝 g')) (hm : Tendsto m l (𝓝 m')) (hb : Tendsto b l (𝓝 b')) :
    Tendsto (fun i => meshPotential (H i) ∅ (g i) (m i) (b i) (φ i)) l
      (𝓝 (BMS.potential univ g' m' b' ψ)) := by
  refine extend_odd ho hH (hφ.prodMk_nhds (hg.prodMk_nhds (hm.prodMk_nhds hb)))
    (fun n p => meshPotential n ∅ p.2.1 p.2.2.1 p.2.2.2 p.1) _ ?_
  intro N hN ht z hz
  exact potential_seq hN ht hz.fst_nhds hz.snd_nhds.fst_nhds hz.snd_nhds.snd_nhds.fst_nhds
    hz.snd_nhds.snd_nhds.snd_nhds

end
end ConformalQFT.Lattice.Mesh
