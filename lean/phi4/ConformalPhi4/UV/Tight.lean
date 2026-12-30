import ConformalPhi4.UV.FixedLength
import ConformalPhi4.UV.Dyadic

/-! 紫外紧性归结为一族单位球检验的平移一致一阶矩。 -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap ENNReal
namespace ConformalPhi4.Flow.FC.UV
open DCutoff Limit BMS
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

/-- 只用一种紧支磨光核的二进伸缩和平移。
缩放因子 512^i 支付三维归一化和六次求导。 -/
def LocalMoment (π : Law) (B : ℝ) :=
  ∀ (i : ℕ) (x : E3), Integrable (fun φ => |localAt i φ x|) π ∧
    (∫ φ, |localAt i φ x| ∂π) ≤ 512^i * (B+B)

variable {π : Law} {B : ℝ} [IsProbabilityMeasure π]

theorem LocalMoment.ae (h : LocalMoment π B) :
    ∀ᵐ φ ∂π, ∀ i, Integrable (fun y => |localAt i φ y| * wt4 y) := by
  rw [ae_all_iff]
  intro i
  let F := fun (φ : Field R3) (x : E3) => |localAt i φ x| * wt4 x
  have hm : Measurable (Function.uncurry F) :=
    ((Smear.fv_meas (dTest i)).comp
      (measurable_fst.prodMk (euclid.continuous.measurable.comp measurable_snd))).norm.mul
      (((measurable_norm.const_add 1).pow_const _).comp measurable_snd)
  have hI : Integrable (Function.uncurry F) (π.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (h i y).1.mul_const (wt4 y),?_⟩
    refine (wt4_int.const_mul (512^i * (B+B))).mono'
      hm.aestronglyMeasurable.prod_swap.norm.integral_prod_right' (ae_of_all _ fun y => ?_)
    have hp (φ) : 0 ≤ F φ y := mul_nonneg (abs_nonneg _) (wt4_pos _).le
    simp only [Function.uncurry,Real.norm_of_nonneg (hp _)]
    rw [Real.norm_of_nonneg (integral_nonneg hp)]
    unfold F
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h i y).2 (wt4_pos y).le
  exact hI.prod_right_ae

theorem LocalMoment.partials (h : LocalMoment π B) (hB : 0 ≤ B) (j : ℕ) :
    Integrable (fun φ => costSum φ j) π ∧
      (∫ φ, costSum φ j ∂π) ≤ 2 * avgCost B := by
  have hzero : avg4 (fun _ => 0) = 0 := by simp [avg4]
  have hi : Integrable (fun _ : Field R3 => avg4 (fun _ => 0)) π := integrable_const _
  have hz : (∫ _φ : Field R3, avg4 (fun _ => 0) ∂π) ≤ 0 := by simp [avg4]
  have hp := decomp_moment (p := fun _ => fun _ => 0) (T := id) (j := j)
    hi hz hB (fun i _ => h i) measurable_id
  simpa only [decompCost,hzero,mul_zero,zero_add,id_eq,costSum] using hp

theorem LocalMoment.estimate (h : LocalMoment π B) (hB : 0 ≤ B)
    (hg : ∀ᵐ φ ∂π, ∃ N, φ ∈ goodFields N) {K : ℕ} (hK : 0 < K) :
    π (FieldBorel.KK R3 16 K)ᶜ ≤ ENNReal.ofReal (2*avgCost B/K) := by
  let bad (j : ℕ) := {φ | (K:ℝ) < costSum φ j}
  have hm : Monotone bad := by
    intro i j hij φ hφ
    exact lt_of_lt_of_le hφ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hij) (fun k _ _ => mul_nonneg (dCoeff_pos k).le (avg4_pos _)))
  have hu : (FieldBorel.KK R3 16 K)ᶜ ≤ᵐ[π] ⋃ j, bad j := by
    filter_upwards [hg,h.ae] with φ hφ hi
    intro hn
    by_contra h'
    obtain ⟨N,hN⟩ := hφ
    exact hn (good_kk hN hi fun j => le_of_not_gt fun he => h' (mem_iUnion.mpr ⟨j,he⟩))
  refine (measure_mono_ae hu).trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun j => ?_
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hn (φ) : 0 ≤ costSum φ j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (dCoeff_pos i).le (avg4_pos _)
  obtain ⟨hi,he⟩ := h.partials hB j
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (K:ℝ)
  refine (measure_mono (s := bad j) (t := {φ | (K:ℝ) ≤ costSum φ j})
    (fun φ hx => (show (K:ℝ) < costSum φ j from hx).le)).trans ?_
  rw [← ofReal_measureReal (μ := π)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hk).mpr ((mul_comm ..).le.trans (ht.trans he)))

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {e : ℝ}
  {W : Thresholds P} {w : Weights} {O : Orbit P e}

def UniformMoment (O : Orbit P e) :=
  ∃ B ≥ (0:ℝ), ∀ (a : ℝ) (ha : 0 < a), a ≤ 1 →
    ∀ π, IR (scalingDimension e) ρ O.g O.m ha π → LocalMoment π B

theorem UniformMoment.tight (h : UniformMoment O) (H : Ready W w e) : Tight O := by
  obtain ⟨B,hB,h⟩ := h
  intro δ hδ
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (2*avgCost B/k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  obtain ⟨K,hk,hK⟩ := ((ht.eventually_le_const hδ).and (eventually_gt_atTop 0)).exists
  refine ⟨16,K,fun a ha ha' π hπ => ?_⟩
  have := hπ.1
  exact ((h a ha ha' π hπ).estimate hB (hπ.ae_good (H.hasData O ha)) hK).trans hk

end
end ConformalPhi4.Flow.FC.UV
