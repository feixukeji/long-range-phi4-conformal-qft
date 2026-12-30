import ConformalPhi4.UV.Bulk.WickPair

/-! 在点对区域上用可积的 nk 控制核。有限层 L∞ 常数不进入结果。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.UV.Bulk
open BMS Tiling Classical Extraction Polymer Coupling
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
set_option Elab.async false

namespace Bilocal

variable {X : Finset Blk} {L i : ℕ} {h b d : ℝ} {w w' : WeightedKernels}
    {g g' : ℂ} {C D : E3 → ℝ}
local notation "V" => Space X

lemma raw_meas (B : TraceBound 6 (by decide) X) (g : ℂ) (hw : FiniteKernel w)
    (hc : Measurable C) (φ : V) :
    AEStronglyMeasurable (fun z => raw g C w z φ) (volume.restrict (tX X)) := by
  have hm (f : E3 × E3 → E3) (hf : Continuous f) :
      AEStronglyMeasurable (fun z => (fieldValue φ (f z):ℂ)) (volume.restrict (tX X)) := by
    obtain ⟨A,_,ha⟩ := B.pair_value f hf
    exact (Lp.aestronglyMeasurable (A φ)).congr (ha φ)
  have hu := hm Prod.fst continuous_fst
  have hv := hm Prod.snd continuous_snd
  have hr : AEStronglyMeasurable (fun z : E3 × E3 => (C (z.1-z.2):ℂ))
      (volume.restrict (tX X)) :=
    (Complex.continuous_ofReal.measurable.comp (hc.comp
      (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  have hk (p) := (hw.pair (X := X) p).aestronglyMeasurable
  unfold raw W33 W22 W11
  push_cast
  repeat' first
    | exact hu
    | exact hv
    | exact hr
    | exact hk _
    | exact aestronglyMeasurable_const
    | apply AEStronglyMeasurable.pow
    | apply AEStronglyMeasurable.add
    | apply AEStronglyMeasurable.sub
    | apply AEStronglyMeasurable.mul

lemma raw_integral (hx : IsPoly L i X) (g : ℂ) (C : E3 → ℝ) (w : WeightedKernels) :
    Mixed.avg (volume.restrict (tX X)) (raw g C w) =
      localQ (X := X) (hσ := (show 2 ≤ 6 by decide)) L i g C w := by
  funext φ
  rw [localQ,if_pos hx,← integral_const_mul]; rfl

lemma raw_reg (B : TraceBound 6 (by decide) X) (hx : IsPoly L i X)
    (g : ℂ) (hw : FiniteKernel w) (hc : Measurable C) (hb : ∀ y, |C y| ≤ b) :
    Regular (Mixed.avg (volume.restrict (tX X)) (raw (X := X) g C w)) := by
  rw [raw_integral hx]
  exact B.localQ_regular i g hw (memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp (hc.comp
      (measurable_fst.sub measurable_snd))).aestronglyMeasurable b
    (Eventually.of_forall fun z => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hb _))

def cost (h b : ℝ) := 10*(rawCost h b * (2 * Nk))

lemma cost_nn (hh : 0 ≤ h) (hb : 0 ≤ b) : 0 ≤ cost h b :=
  mul_nonneg (by norm_num) (mul_nonneg (rawCost_nn hh hb) (mul_nonneg zero_le_two Nk_nonneg))

theorem q_pair (B : TraceBound 6 (by decide) X) (hL : 0 < L) (hx : IsPoly L i X)
    (hn : X.card ≤ 2) (hh : 1 ≤ h) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hg : Near b d g g') (hc : CovPair b d C D) (hC : Measurable C) (hD : Measurable D)
    (hw : KernelPair b d w w') (hf : FiniteKernel w) (hf' : FiniteKernel w') (φ : V) :
    Deg h d φ 6 (cost h b) (localQ L i g C w) (localQ L i g' D w') := by
  have hp := zero_lt_one.trans_le hh
  have hv := rawCost_nn hp.le hb
  let A := fun z : E3 × E3 => nk (z.1-z.2)
  have hu : ∀ᵐ z ∂volume.restrict (tX X), ∀ x : V,
      JetPair h d (rawCost h b * A z * size x ^ 6) x (raw g C w z) (raw g' D w' z) := by
    filter_upwards [ae_restrict_mem (tX_meas X),ae_restrict_of_ae ae_ne,
      ae_restrict_of_ae (ae_all_iff.mpr (rep_near hw hb hd))] with z hz he hk x
    exact (raw_point hL hx B hh hd hg hc hz
      (norm_pos_iff.mpr fun e => he 0 (by rw [e]; rfl)) hk x).jet
  have ha (z) : |C z| ≤ b := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (hc z).1.fst
  have ha' (z) : |D z| ≤ b := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (hc z).1.snd
  have ht := Mixed.average_pair hp hd ((kern_int X).const_mul (rawCost h b))
    (raw_meas B g hf hC) (raw_meas B g' hf' hD) (raw_reg B hx g hf hC ha)
    (raw_reg B hx g' hf' hD ha') hu φ
  rw [raw_integral hx,raw_integral hx,integral_const_mul] at ht
  refine ⟨hp,hd,cost_nn hp.le hb,ht.mono hd ?_⟩
  have h₀ : (X.card:ℝ) ≤ 2 := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((kern_bd X).trans (mul_le_mul_of_nonneg_right h₀ Nk_nonneg)) hv)
    (by norm_num)) (pow_nonneg (size_pos _).le _)

end Bilocal

end
end ConformalPhi4.Flow.FC.UV.Bulk
