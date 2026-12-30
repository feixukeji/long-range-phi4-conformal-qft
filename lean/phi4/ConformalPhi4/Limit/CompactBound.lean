import ConformalPhi4.Limit.Stationary

open MeasureTheory Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
open FieldBorel (KK)
open WeakConv (KK_compact)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {p : Ω → E3 → ℝ} {T : Ω → Field R3} {A B : ℝ} {j N : ℕ}

def avgCost (B : ℝ) := dConst * (B+B) * mass4

lemma avgCost_nn (hB : 0 ≤ B) : 0 ≤ avgCost B :=
  mul_nonneg (mul_nonneg dConst_pos.le (add_nonneg hB hB)) mass4_nn

lemma dCoeff_scale (B : ℝ) (i : ℕ) :
    dCoeff i * (512^i * (B+B) * mass4) = (1/4)^i * avgCost B := by
  unfold dCoeff avgCost
  have he : (1/2048:ℝ)^i * 512^i = (1/4)^i := by rw [← mul_pow]; norm_num
  rw [← he]; ring

lemma decomp_moment (hp : Integrable (fun ω => avg4 (p ω)) Q)
    (ha : (∫ ω, avg4 (p ω) ∂Q) ≤ A) (hb : 0 ≤ B)
    (hl : ∀ i ∈ Finset.range j, ∀ x,
      Integrable (fun ω => |localAt i (T ω) x|) Q ∧
        (∫ ω, |localAt i (T ω) x| ∂Q) ≤ 512^i * (B+B)) (hm : Measurable T) :
    Integrable (fun ω => decompCost j (T ω) (p ω)) Q ∧
      (∫ ω, decompCost j (T ω) (p ω) ∂Q) ≤ dCoeff j * A + 2 * avgCost B := by
  have h (i) (hi : i ∈ Finset.range j) := avg4_moment (p := fun ω => localAt i (T ω))
    ((Smear.fv_meas (dTest i)).comp
      ((hm.comp measurable_fst).prodMk (euclid.continuous.measurable.comp measurable_snd))) (hl i hi)
  have hi (i) (hi : i ∈ Finset.range j) := (h i hi).1.const_mul (dCoeff i)
  refine ⟨(hp.const_mul _).add (integrable_finsetSum _ hi),?_⟩
  simp only [decompCost,integral_add (hp.const_mul _) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi,integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ha (dCoeff_pos _).le) ?_
  calc
    _ ≤ ∑ i ∈ Finset.range j, (1/4)^i * avgCost B := Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (h i hi).2 (dCoeff_pos i).le).trans_eq (dCoeff_scale B i)
    _ ≤ 2 * avgCost B := by
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (avgCost_nn hb)
      have hx := geom_sum_mul (1/4:ℝ) j
      nlinarith only [hx,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) j]

set_option maxRecDepth 6000 in
theorem decomp_compact (hN : 0 < N) (hm : Measurable T)
    (hp : ∀ᵐ ω ∂Q, Continuous (p ω) ∧ (∃ C, ∀ x, |p ω x| ≤ C) ∧
      ∀ f : Test, T ω f = ∫ x, p ω x * (raw f : E3 → ℝ) x)
    (hi : Integrable (fun ω => decompCost j (T ω) (p ω)) Q)
    (ha : (∫ ω, decompCost j (T ω) (p ω) ∂Q) ≤ A) :
    (Q.map T) (KK R3 16 N)ᶜ ≤ ENNReal.ofReal (A / N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let S := fun ω => decompCost j (T ω) (p ω)
  have he : T ⁻¹' (KK R3 16 N)ᶜ ≤ᵐ[Q] {ω | (N:ℝ) ≤ S ω} := by
    filter_upwards [hp] with ω h
    obtain ⟨hc,⟨C,hb⟩,hv⟩ := h
    intro hω
    by_contra! hn'
    have hn'' : S ω ≤ N := le_of_not_ge hn'
    exact hω fun f => (decompose hc hb hv j f).trans
      (mul_le_mul_of_nonneg_right hn'' (apply_nonneg _ _))
  rw [Measure.map_apply hm (KK_compact 16 N).isClosed.measurableSet.compl]
  refine (measure_mono_ae he).trans ?_
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => decompCost_pos ..) hi (N:ℝ)
  rw [← ofReal_measureReal (μ := Q)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hn).mpr ((mul_comm ..).le.trans (ht.trans ha)))

variable {D : DCutoff} {Δ g μ : ℝ} {L n m : ℕ} {u : ℕ → Law}

theorem cut_compact (hL : 1 ≤ L) (hd : 1 ≤ 2*Δ) (hg : 0 < g)
    (hu : ∀ q, D.IsCut Δ g μ L n m q (u q)) :
    ∃ A : ℝ, ∀ q j N : ℕ, 0 < N → ∀ B : ℝ, 0 ≤ B →
      (∀ i ∈ Finset.range j, ∀ c ∈ ({(512^i)⁻¹, -(512^i)⁻¹} : Finset ℝ), Abstract.lap (u q) (dLocal i c) ≤ B) →
      u q (KK R3 16 N)ᶜ ≤ ENNReal.ofReal ((dCoeff j * A + 2 * avgCost B) / N) := by
  let Λ := (L:ℝ)^n
  have hΛ : 0 < Λ := pow_pos (by exact_mod_cast hL : 0 < (L:ℝ)) _
  have hΔ := Real.rpow_pos_of_pos hΛ Δ
  obtain ⟨K,_,hk⟩ := tilted_point D hL hd (n+m) hg μ
  refine ⟨Λ^Δ * K * mass4,fun q j N hN B hb hl => ?_⟩
  obtain ⟨γ,T,law,hm,he,hi,_,heq⟩ := hu q
  have := law.1
  let U := fun φ => -D.V Δ g μ (side L (n+m) q) φ
  let Q := γ.tilted U
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hi
  let p := fun (φ : Sm) (x : E3) => Λ^Δ * eval φ (Λ • euclid x)
  have hm' : Measurable (Function.uncurry p) := (eval_joint.comp
    (measurable_fst.prodMk (((continuous_const_smul Λ).comp euclid.continuous).measurable.comp
      measurable_snd))).const_mul _
  have hh (x : E3) : Integrable (fun φ => |p φ x|) Q ∧ (∫ φ, |p φ x| ∂Q) ≤ Λ^Δ * K := by
    obtain ⟨h1,h2⟩ := hk q γ law (WithLp.ofLp (Λ • euclid x))
    simp only [p,abs_mul,abs_of_pos hΔ,integral_const_mul]
    exact ⟨h1.const_mul _,mul_le_mul_of_nonneg_left h2 hΔ.le⟩
  have hp : ∀ᵐ φ ∂Q, Continuous (p φ) ∧ (∃ C, ∀ x, |p φ x| ≤ C) ∧
      ∀ f : Test, T φ f = ∫ x, p φ x * (raw f : E3 → ℝ) x := by
    apply (tilted_absolutelyContinuous γ U).ae_le
    filter_upwards [law.2.2.2.2,he] with φ hp hφ
    obtain ⟨C,_,hb⟩ := periodic_bound (Volume.side_positive hL _ _) hp
    refine ⟨continuous_const.mul ((eval_cont φ).comp
      ((continuous_const_smul Λ).comp euclid.continuous)),⟨Λ^Δ*C,fun x => ?_⟩,fun f => ?_⟩
    · unfold p; rw [abs_mul,abs_of_pos hΔ]
      exact mul_le_mul_of_nonneg_left (hb _) hΔ.le
    rw [hφ,← int_R3]; rfl
  obtain ⟨ha,hb'⟩ := avg4_moment hm' hh
  have hj (i) (hi : i ∈ Finset.range j) (x) :
      Integrable (fun ω => |localAt i (T ω) x|) Q ∧
        (∫ ω, |localAt i (T ω) x| ∂Q) ≤ 512^i * (B+B) := by
    have H := localAt_moment hL hg (hu q) i (hl i hi) x
    have hv : AEStronglyMeasurable (fun φ => |localAt i φ x|) (Q.map T) :=
      (FieldBorel.cont_ev _).abs.aestronglyMeasurable
    rw [heq,integrable_map_measure hv hm.aemeasurable,integral_map hm.aemeasurable hv] at H
    exact H
  rw [heq]
  exact decomp_compact hN hm hp (decomp_moment ha hb' hb hj hm).1 (decomp_moment ha hb' hb hj hm).2

end
end ConformalPhi4.Limit
