import ConformalPhi4.Limit.CompactBound
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! 第二重紧性。用可数个求值把弱对偶连续单射到可度量空间。
这使 Portmanteau 只需在可数乘积上使用。 -/
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
open FieldBorel (KK)
open WeakConv (KK_compact)

variable {u : ℕ → Law} {v : Law} {δ : ℝ≥0∞}

lemma compact_pass [∀ q, IsProbabilityMeasure (u q)] [IsProbabilityMeasure v]
    (hw : WeakLim u atTop v) {K : Set (Field R3)} (hk : IsCompact K)
    (h : ∀ᶠ q in atTop, u q Kᶜ ≤ δ) : v Kᶜ ≤ δ := by
  obtain ⟨S,hS,hd⟩ := SchwartzSep.exists_dense (E := R3)
  have := hS.to_subtype
  let e := fun (φ : Field R3) (f : S) => φ f.val
  have hc : Continuous e := continuous_pi fun _ => FieldBorel.cont_ev _
  have he : Function.Injective e := by
    intro φ ψ h
    obtain ⟨m,N,hb⟩ := FieldBorel.exists_bd (φ-ψ)
    refine ContinuousLinearMap.ext fun f => sub_eq_zero.mp (abs_nonpos_iff.mp ?_)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨d,hd',ht⟩ := hd m f (ε/(N+1)) (by positivity)
    have h0 : (φ-ψ) d = 0 := sub_eq_zero.mpr (congrFun h ⟨d,hd'⟩)
    have H := hb (f-d)
    rw [map_sub,h0,sub_zero] at H
    rw [zero_add]
    exact H.trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one) ht
      (apply_nonneg _ _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))
  have ho := (hk.image hc).isClosed.isOpen_compl
  have hmap (μ : ProbabilityMeasure (Field R3)) :
      ((μ.map hc.measurable.aemeasurable : ProbabilityMeasure _) : Measure _) (e '' K)ᶜ =
        (μ : Law) Kᶜ := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hc.measurable ho.measurableSet,
      Set.preimage_compl,Set.preimage_image_eq _ he]
  let p : ℕ → ProbabilityMeasure (Field R3) := fun q => ⟨u q,inferInstance⟩
  let w : ProbabilityMeasure (Field R3) := ⟨v,inferInstance⟩
  have ht : Tendsto p atTop (𝓝 w) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hw
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p w ht hc) ho
  simp only [hmap] at H
  exact H.trans ((liminf_le_liminf h).trans_eq (liminf_const δ))

variable {D : DCutoff} {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε g μ B M : ℝ} {A : D.Dynamics P ε} {n m k : ℕ}

theorem vol_compact (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g)
    (hu : ∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q))
    [IsProbabilityMeasure v] (hw : WeakLim u atTop v)
    (hM : ∀ i : ℕ, ∀ c : ℝ, |c| ≤ (512^i)⁻¹ → BoundedTest 1 M (c • dTest i))
    (hb : FamilyBound A 1 M B) (hk : 0 < k) :
    v (KK R3 16 k)ᶜ ≤ ENNReal.ofReal (2 * avgCost (|B|+1) / k) := by
  have hp (q) : IsProbabilityMeasure (u q) := by
    obtain ⟨_,_,_,_,_,_,hp,_⟩ := hu q
    exact hp
  obtain ⟨C,h⟩ := cut_compact P.odd.pos (dim_lower A) hg hu
  have hv := cut_moments hs hc hg hu
  have hlim : Tendsto (fun j => ENNReal.ofReal ((dCoeff j * C + 2 * avgCost (|B|+1)) / k))
      atTop (𝓝 (ENNReal.ofReal (2 * avgCost (|B|+1) / k))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [zero_mul,zero_add] using
      (((dCoeff_zero.mul_const C).add_const (2 * avgCost (|B|+1))).div_const (k:ℝ))
  refine ge_of_tendsto hlim (Eventually.of_forall fun j =>
    compact_pass hw (KK_compact 16 k) ?_)
  have h' : ∀ᶠ q in atTop, ∀ i ∈ Finset.range j,
      ∀ c ∈ ({(512^i)⁻¹, -(512^i)⁻¹} : Finset ℝ), Abstract.lap (u q) (dLocal i c) ≤ |B|+1 := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun c hci => ?_
    have hl : |c| ≤ (512^i)⁻¹ := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hci
      rcases hci with rfl|rfl <;> simp [abs_of_pos (by positivity : (0:ℝ) < (512^i)⁻¹)]
    have hz := (hb _ _ hc hg n m u hu _ (hM i c hl)).2
    exact (hv.2 (dLocal i c) (dLocal_cs _ _)).eventually_le_const
      ((hz.trans (le_abs_self _)).trans_lt (lt_add_one _))
  exact h'.mono fun q hh => h q j k hk _ (by positivity) hh

theorem joint_tight (hs : SingleFormula D P ε)
    (hb : ∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B)
    (hc : A.Critical g μ) (hg : 0 < g)
    {w : ℕ → ℕ → ℕ → Law} {z : ℕ → ℕ → Law}
    (hu : ∀ n m q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (w n m q))
    (hw : ∀ n m, IsProbabilityMeasure (z n m) ∧ WeakLim (w n m) atTop (z n m)) :
    IsTightMeasureSet (Set.range (Function.uncurry z)) := by
  obtain ⟨M,hM,ht⟩ := dTest_bounded
  obtain ⟨B,hB⟩ := hb 1 M hM
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * avgCost (|B|+1) / k))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  obtain ⟨k,hk,hk'⟩ := ((hlim.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  refine ⟨_,KK_compact (E := R3) 16 k,?_⟩
  rintro _ ⟨⟨n,m⟩,rfl⟩
  have := (hw n m).1
  exact (vol_compact hs hc hg (hu n m) (hw n m).2 ht hB hk').trans hk

end
end ConformalPhi4.Limit
