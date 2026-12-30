import ConformalPhi4.WardBulkKernel

/-! Norm of the bilocal part of the initial bulk differential. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ContDiff ComplexConjugate
namespace ConformalPhi4.BMS.Wick
noncomputable section
open Flow Flow.FC Tiling Classical Projection Spatial
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000
variable {σ L : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk} (x y : X)
  (B : TraceBound σ hσ X) {h : ℝ} {g m c : ℝ}
  {w : E3 → ℝ} (hw : Continuous w)
  (hX : ∀ i ∈ X, i.lev = 0) (hh : 0 < h)
local notation "VX" => Field σ hσ X
variable {b : ℝ} (hb : 0 ≤ b) (hbw : ∀ z, |w z| ≤ b)

def pairCost (b g m c h : ℝ) := ENNReal.ofReal b * (slopeCost g m c h)^2

lemma pairCost_fin (b g m c h : ℝ) : pairCost b g m c h ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (slopeCost_fin g m c h))

include B hX hh hbw in
theorem pair_jet (z : E3 × E3) (φ : VX) :
    JetBound h φ (onPair w g m c z) (size h φ ^ 6 * pairCost b g m c h) := by
  unfold onPair
  by_cases hz : z ∈ tX X
  swap
  · simp only [if_neg hz]
    exact ⟨Regular.const _,(fieldJet_const_le φ h (0:ℂ)).trans (by simp)⟩
  have hz' := hz
  obtain ⟨a,ha,d,hd,h₁,h₂,_⟩ := hz'
  have hu : JetBound h φ (fun _ => (w (z.1-z.2):ℂ)) (ENNReal.ofReal b) :=
    ⟨Regular.const _,(fieldJet_const_le φ h _).trans (ENNReal.ofReal_le_ofReal
      (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hbw _))⟩
  have hj := (hu.mul (slope_jet ⟨a,ha⟩ (cb_sub_cube h₁) B g m c hh φ) hh.le).mul
    (slope_jet ⟨d,hd⟩ (cb_sub_cube h₂) B g m c hh φ) hh.le
  simp only [if_pos hz,body_on (w := w) (g := g) (m := m) (c := c) ⟨a,ha⟩ ⟨d,hd⟩ hX h₁ h₂]
  exact ⟨hj.1,hj.2.trans_eq (by unfold pairCost; ring)⟩

include B hw hX hh hbw in
theorem pair_dom (g m c : ℝ) :
    ∃ K : E3 × E3 → Activity σ hσ X, (∀ z, (K z).toFun = onPair w g m c z) ∧
      SharpDom (volume.restrict (tX X)) K := by
  have := finite_pair_volume X
  choose K hK using fun z => (pair_jet B (g := g) (m := m) (c := c) hX hh hbw z 0).1
  refine ⟨K,hK,SharpDom.of_jet hh ?_ ?_⟩
  · intro j hj φ
    simp only [hK]
    exact pair_measurable B hw hX j hj φ
  intro φ
  obtain ⟨C,hC,hs⟩ := size_locally B hh φ
  let q := C^6 * pairCost b g m c h
  have hq : q ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) (pairCost_fin b g m c h)
  refine ⟨_,hs,_,integrable_const q.toReal,fun _ => ENNReal.toReal_nonneg,fun z ψ hψ => ?_⟩
  rw [hK,ENNReal.ofReal_toReal hq]
  exact (pair_jet B hX hh hbw z ψ).2.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hψ 6) zero_le)

def pairAverage (w : E3 → ℝ) (g m c : ℝ) (φ : VX) :=
  ∫ z in tX X, pairBody w g m c z φ

lemma volume_pair_le (X : Finset Blk) (hc : X.card ≤ 2) :
    (volume : Measure (E3 × E3)) (tX X) ≤ 4 := by
  have hs : tX X ⊆ (cbU X) ×ˢ (cbU X) := by
    rintro z ⟨i,hi,j,hj,h₁,h₂,_⟩
    exact ⟨Set.mem_biUnion hi h₁, Set.mem_biUnion hj h₂⟩
  refine (measure_mono hs).trans ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  have ha : (volume : Measure E3) (cbU X) ≤ 2 := (cbU_vol X).trans (by exact_mod_cast hc)
  exact (mul_le_mul ha ha zero_le zero_le).trans (by norm_num)

include B hw hX hh hbw in
theorem pair_bound (hc : X.card ≤ 2) (g m c : ℝ) :
    Regular (pairAverage (X := X) (hσ := hσ) w g m c) ∧
    Budget h 6 (pairAverage (X := X) (hσ := hσ) w g m c) (pairCost b g m c h * 4) := by
  obtain ⟨K,hK,hd⟩ := pair_dom B hw hX hh hbw g m c
  have he : pairAverage (X := X) (hσ := hσ) w g m c = fun φ => ∫ z in tX X, K z φ := by
    funext φ
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (tX_meas X)] with z hz
    rw [hK,onPair,if_pos hz]
  rw [he]
  refine ⟨⟨hd.average B,rfl⟩,fun φ => ?_⟩
  refine (hd.average_jet B h φ).trans ((lintegral_mono (g := fun _ =>
    size h φ^6 * pairCost b g m c h) fun z => ?_).trans ?_)
  · rw [hK]; exact (pair_jet B hX hh hbw z φ).2
  rw [lintegral_const,Measure.restrict_apply_univ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (volume_pair_le X hc) zero_le

end
end ConformalPhi4.BMS.Wick
