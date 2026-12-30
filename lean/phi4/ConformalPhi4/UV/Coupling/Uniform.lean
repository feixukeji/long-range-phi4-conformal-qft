import ConformalPhi4.UV.Coupling.Coefficients
import ConformalPhi4.BMSInsertionJet

/-! 把固定聚合物上的样本收敛变成对根一致的小量。
只对截断在 1 的块范数取二阶矩，避免另加 Sobolev 嵌入常数。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Coupling
open BMS Tiling Classical TopologicalSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
    (O : Orbit P ε) (J : O.S.rg.Shell)

def defect (k : ℕ) (ζ : Sm) := min 1 (C2 0 (linked O k ζ - ζ))

lemma defect_range (k : ℕ) (ζ : Sm) : defect O k ζ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (apply_nonneg _ _),min_le_left _ _⟩

lemma defect_zero (ζ : Sm) : Tendsto (fun k => defect O k ζ) atTop (𝓝 0) :=
  squeeze_zero (fun k => (defect_range O k ζ).1)
    (fun _ => (min_le_right ..).trans (c2_le_direction (mem_singleton_self (FSp.Δ₀)) _))
    (linked_dir O ζ {FSp.Δ₀})

lemma center_meas : Measurable (C2 0) := by
  let : Nonempty (cube 0) := ⟨⟨_,ctr_mem 0⟩⟩
  let y := denseSeq (cube 0)
  refine measurable_of_Iic fun r => ?_
  by_cases hr : 0 ≤ r
  · have he : C2 0 ⁻¹' Set.Iic r = ⋂ a : {a // a ∈ mi 2}, ⋂ n : ℕ,
        {ζ : Sm | |(pa a.val ζ : E3 → ℝ) (y n)| ≤ r} := by
      ext ζ
      simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_iInter,Set.mem_ofPred_eq]
      constructor
      · exact fun h a n => (le_C2 ζ (mem_mi.mp a.property) (y n).property).trans h
      intro h
      refine C2_le ζ hr (fun a ha z hz => ?_)
      have hh : Set.range y ⊆ {w : cube 0 | |(pa a ζ : E3 → ℝ) w| ≤ r} := by
        rintro _ ⟨n,rfl⟩; exact h ⟨_,mem_mi.mpr ha⟩ n
      have hc := isClosed_le (((sm_cont (pa a ζ)).comp
        (continuous_subtype_val (p := fun z => z ∈ cube 0))).abs) (continuous_const (y := r))
      exact closure_minimal hh hc (denseRange_denseSeq (cube 0) ⟨z,hz⟩)
    rw [he]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun n =>
      measurableSet_le (((ev_meas_at _).comp (pa_meas _)).abs) measurable_const
  have he : C2 0 ⁻¹' Set.Iic r = ∅ := Set.eq_empty_of_forall_notMem fun ζ h =>
    hr ((apply_nonneg (C2 0) ζ).trans h)
  rw [he]; exact MeasurableSet.empty

lemma defect_meas (k : ℕ) : Measurable (defect O k) :=
  measurable_const.min (center_meas.comp ((smooth_meas _ _).sub measurable_id))

def price (k : ℕ) := ∫ ζ, (defect O k ζ)^2 ∂J.M.P

lemma price_zero : Tendsto (price O J) atTop (𝓝 0) := by
  have := J.M.probability
  have h := tendsto_integral_of_dominated_convergence (μ := J.M.P) (f := fun _ => (0:ℝ))
    (F := fun k ζ => (defect O k ζ)^2) (fun _ => (1:ℝ))
    (fun k => ((defect_meas O k).pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (defect_range O k ζ).1 (defect_range O k ζ).2)
    (ae_of_all _ fun ζ => by simpa using (defect_zero O ζ).pow 2)
  simpa only [integral_zero,price] using! h

def move (x : Blk) : E3 := fun i => -(x.pos i : ℝ)

lemma linked_shift (k : ℕ) (a : E3) (ζ : Sm) :
    linked O k (shiftSmooth a ζ) = shiftSmooth a (linked O k ζ) := by
  have hs : 0 < ((P.L:ℝ)^k)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans P.L1) _)
  apply Subtype.ext
  funext y
  simp only [linked,shiftSmooth_apply,smooth_apply _ hs,Cov141.sm]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp; rw [sub_right_comm])

lemma shifted_le (x : Blk) (ζ : Sm) : C2 x.pos ζ ≤ C2 0 (shiftSmooth (move x) ζ) := by
  apply C2_le _ (apply_nonneg _ _)
  intro a ha y hy
  have hz : y + move x ∈ cube 0 := by
    refine mem_cube.mpr fun i => ?_
    simpa [move,sub_eq_add_neg] using mem_cube.mp hy i
  have hh := le_C2 (shiftSmooth (move x) ζ) ha hz
  rwa [pa_shiftSmooth,shiftSmooth_apply,add_sub_cancel_right] at hh

def charge (k : ℕ) (x : Blk) (ζ : Sm) := defect O k (shiftSmooth (move x) ζ)

lemma charge_cost (k : ℕ) (x : Blk) :
    MemLp (charge O k x) 2 J.M.P ∧ (∫ ζ, (charge O k x ζ)^2 ∂J.M.P) = price O J k := by
  have := J.M.probability
  have hm := J.M.measurePreserving_shiftSmooth (move x)
  refine ⟨MemLp.of_bound ((defect_meas O k).comp hm.measurable).aestronglyMeasurable 1
    (ae_of_all _ fun ζ => ?_),?_⟩
  · exact (Real.norm_of_nonneg (defect_range O k _).1).le.trans (defect_range O k _).2
  unfold price
  conv => rhs; rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable ((defect_meas O k).pow_const 2).aestronglyMeasurable).symm

theorem charge_sum (X : Finset Blk) (k : ℕ) (ζ : Sm) :
    min 1 (directionNorm O.S.rg.σ O.S.rg.hσ X
      (restrictSmooth O.S.rg.σ O.S.rg.hσ X (linked O k ζ-ζ))) ≤ ∑ x ∈ X, charge O k x ζ := by
  have hn (x) (_ : x ∈ X) : 0 ≤ charge O k x ζ := (defect_range O k _).1
  rcases le_or_gt 1 (∑ x ∈ X, charge O k x ζ) with h|h
  · exact (min_le_left ..).trans h
  refine (min_le_right ..).trans (directionNorm_restrict_le _ (sum_nonneg hn) fun x hx => ?_)
  have ha := single_le_sum hn hx
  have hh : charge O k x ζ < 1 := ha.trans_lt h
  refine (shifted_le x _).trans (le_trans ?_ ha)
  unfold charge defect at hh ⊢
  rw [linked_shift] at hh ⊢
  have he : shiftSmooth (move x) (linked O k ζ-ζ) =
      shiftSmooth (move x) (linked O k ζ) - shiftSmooth (move x) ζ := rfl
  rw [he,min_eq_right (lt_of_not_ge fun he => hh.not_ge (le_min le_rfl he)).le]

end
end ConformalPhi4.Flow.FC.UV.Coupling
