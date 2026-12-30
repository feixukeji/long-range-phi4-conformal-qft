import ConformalPhi4.Point.Interval
import ConformalPhi4.Point.Window
import ConformalPhi4.Point.Torus

/-! 实际环面关联的局部估计足以给出 FiniteDensities。先在任意固定窗内去体积，
再让两个尺度同时趋于无穷，任一步都不假设存在逐点极限。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume BMS Limit
set_option maxHeartbeats 1800000
variable {n : ℕ} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C B : ℝ} {A : D.Dynamics P ε} {ν : Law} {U : PairPlan P}
  {F : Dynamics.Frame A g μ C B}

def torusAt (d : LimitData A g μ ν) (n k q : ℕ) (x : Fin n → R3) :=
  torus D (scalingDimension ε) g μ P.L k k q (d.gaussian k k q) x

def TorusControl (d : LimitData A g μ ν) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), Even n →
    WindowContinuity (fun k q (x : Conf (Fin n) R3) => torusAt d n k q x) ∧
    ∃ C > (0:ℝ), ∀ (k : ℕ) (R : ℝ), ∀ᶠ q in atTop, ∀ x ∈ Conf (Fin n) R3, ‖x‖ ≤ R →
      |torusAt d n k q x| ≤ densityBound hn (scalingDimension ε) C x

theorem torus_test_limit (d : WardCase F U ν) (k : ℕ)
    (f : Fin n → Test) (hf : ∀ i, HasCompactSupport (f i)) :
    Tendsto (fun q => ∫ x, (∏ i, f i (x i)) * torusAt d.data n k q x) atTop
      (𝓝 (∫ φ, ∏ i, φ (f i) ∂d.data.vol k k)) := by
  have hp (q) : IsProbabilityMeasure (d.data.cut k k q) := by
    obtain ⟨_,_,_,_,_,_,hu,_⟩ := d.data.witness k k q; exact hu
  have := (d.data.first k k).1
  have h := cut_moments d.ready.2.2.2.1 F.critical d.positive (d.data.witness k k)
  exact (h.products (d.data.first k k).2 f hf).2.congr fun q =>
    torus_moment P.odd.pos (dim_lower A) d.positive (d.data.law k k q) (d.data.witness k k q) f

private lemma window_prod {f : Fin n → Test} (hf : ∀ i, HasCompactSupport (f i)) :
    ∃ R : ℝ, ∀ x : Fin n → R3, (∏ i, f i (x i)) ≠ 0 → ‖x‖ ≤ R := by
  have hc := isCompact_univ_pi fun i => (hf i).isCompact
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨R,fun x hx => ?_⟩
  rw [← dist_zero_right,← Metric.mem_closedBall]
  refine hR (fun i _ => subset_tsupport (f i) ?_)
  exact fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)

private lemma bounded_integrand (hn : 2 ≤ n) (d : LimitData A g μ ν)
    (hC : 0 ≤ C) (k : ℕ) (hb : ∀ R : ℝ, ∀ᶠ q in atTop, ∀ x ∈ Conf (Fin n) R3,
      ‖x‖ ≤ R → |torusAt d n k q x| ≤ densityBound hn (scalingDimension ε) C x)
    {f : Fin n → Test} (hf : ∀ i, HasCompactSupport (f i)) :
    ∀ᶠ q in atTop, ∀ᵐ x, ‖(∏ i, f i (x i)) * torusAt d n k q x‖ ≤
      C * weighted (scalingDimension ε) f x := by
  obtain ⟨R,hR⟩ := window_prod hf
  filter_upwards [hb R] with q hq
  filter_upwards [ae_conf n] with x hx
  by_cases ht : (∏ i, f i (x i)) = 0
  · rw [ht,zero_mul,norm_zero]
    exact mul_nonneg hC (weighted_nn ..)
  rw [Real.norm_eq_abs,abs_mul,weighted,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((hq _ hx (hR x ht)).trans
    (mul_le_mul_of_nonneg_left (nearest_le_envelope hn x _) hC)) (abs_nonneg _)

theorem finite_of_torus (d : WardCase F U ν) (h : TorusControl d.data) :
    FiniteDensities (scalingDimension ε) d.data.vol := by
  classical
  intro n hn he
  obtain ⟨hm,K,hK,hb⟩ := h n hn he
  let X := Conf (Fin n) R3
  obtain ⟨S,hs,hs',ht⟩ := window_limit (B := fun x : X =>
    densityBound hn (scalingDimension ε) K x) hm
    (fun k x => (hb k ‖x.val‖).mono fun q hq => hq x x.property le_rfl)
  let T := fun k x => if hx : x ∈ X then S k ⟨x,hx⟩ else 0
  have hT (k) (x) (hx : x ∈ X) : T k x = S k ⟨x,hx⟩ := dif_pos hx
  refine ⟨K,T,hK,(equicontinuous_restrict_iff T).mp ?_,
    fun k x hx => by rw [hT _ _ hx]; exact hs' k ⟨x,hx⟩,fun k f hf => ?_⟩
  · have e : X.domRestrict ∘ T = S := by funext k x; exact hT k x x.property
    rwa [e]
  obtain ⟨p,hp,ht'⟩ := ht k
  have hj := weighted_integrable (Δ := scalingDimension ε)
    (by linarith [dim_lower A]) (by linarith [dim_upper A]) f
  refine tendsto_nhds_unique ((torus_test_limit d k f hf).comp hp.tendsto_atTop)
    (tendsto_integral_filter_of_dominated_convergence
      (F := fun i x => (∏ j, f j (x j)) * torusAt d.data n k (p i) x)
      (fun x => K * weighted (scalingDimension ε) f x) ?_
      (hp.tendsto_atTop.eventually (bounded_integrand hn d.data hK.le k (hb k) hf))
      (hj.const_mul K) ?_)
  · refine Eventually.of_forall fun i => ?_
    have := (d.data.law k k (p i)).1
    exact ((Finset.measurable_prod _ fun j _ => (f j).continuous.measurable.comp
      (measurable_pi_apply j)).mul (torus_meas n D _ _ _ P.L k k (p i))).aestronglyMeasurable
  filter_upwards [ae_conf n] with x hx
  rw [hT _ _ hx]
  exact tendsto_const_nhds.mul (ht' ⟨x,hx⟩)

end
end ConformalPhi4.Point
