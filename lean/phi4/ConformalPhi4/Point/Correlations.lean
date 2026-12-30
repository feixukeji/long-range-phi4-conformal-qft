import ConformalPhi4.Point.Compactness
import ConformalPhi4.Point.Convergence
import ConformalPhi4.Point.EvenLaw
import ConformalPhi4.Point.Moments

/-! 从去体积、尚有两个尺度截断的偶数阶估计，得到极限的全 Schwartz
矩公式。仅需 n=m 的对角序列，奇数阶和零阶不需要任何点态假设。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC Limit
set_option maxHeartbeats 1000000
variable {n : ℕ} {ν : Law} {Δ C : ℝ} {z : ℕ → ℕ → Law}

/-- 定理 1.1 之前的有限尺度输入。T 可取对角截断的去体积点密度。
没有给定极限密度，亦不要求点值收敛。 -/
def FiniteDensities (Δ : ℝ) (z : ℕ → ℕ → Law) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), Even n →
    ∃ (C : ℝ) (T : ℕ → (Fin n → R3) → ℝ), 0 < C ∧
      EquicontinuousOn T (Conf (Fin n) R3) ∧
      (∀ k x, x ∈ Conf (Fin n) R3 → |T k x| ≤ densityBound hn Δ C x) ∧
      ∀ k (f : Fin n → Test), (∀ i, HasCompactSupport (f i)) →
        (∫ φ, ∏ i, φ (f i) ∂z k k) = ∫ x, (∏ i, f i (x i)) * T k x

lemma density_trunc {S : (Fin n → R3) → ℝ} (hc : ContinuousOn S (Conf (Fin n) R3))
    {f : Fin n → Test} (hi : Integrable (fun x => (∏ i, f i (x i)) * S x)) :
    Tendsto (fun j => ∫ x, (∏ i, trunc j (f i) (x i)) * S x) atTop
      (𝓝 (∫ x, (∏ i, f i (x i)) * S x)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    density_meas hc (fun i => trunc j (f i))) hi.norm (fun j => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · simp only [norm_mul,Real.norm_eq_abs,Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => trunc_abs j _ _)) (abs_nonneg _)
  exact (tendsto_finsetProd _ fun i _ => trunc_at (f i) (x i)).mul_const _

private def Represents (Δ : ℝ) (ν : Law) (n : ℕ) (S : (Fin n → R3) → ℝ) :=
  ContinuousOn S (Conf (Fin n) R3) ∧
    (∀ hn : 2 ≤ n, ∃ C > (0:ℝ), ∀ x ∈ Conf (Fin n) R3, |S x| ≤ densityBound hn Δ C x) ∧
    ∀ f : Fin n → Test, Integrable (fun x => (∏ i, f i (x i)) * S x) ∧
      (∫ φ, ∏ i, φ (f i) ∂ν) = ∫ x, (∏ i, f i (x i)) * S x

private theorem represented (h : MomentLimit z ν) (hs : DScale Δ ν) (hb : LapBound ν)
    (he : Invariant ν flipTest) (hl : 0 < Δ) (hu : 2*Δ < 3)
    (H : FiniteDensities Δ z) (n : ℕ) : ∃ S, Represents Δ ν n S := by
  have := h.prob
  by_cases hz : n = 0
  · subst n
    refine ⟨fun _ => 1,continuousOn_const,fun hn => by omega,fun f => ?_⟩
    have hp : IsProbabilityMeasure (volume : Measure (Fin 0 → R3)) :=
      ⟨Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure R3))⟩
    simp
  by_cases ho : Odd n
  · refine ⟨fun _ => 0,continuousOn_const,fun hn => ⟨1,one_pos,fun x _ => ?_⟩,
      fun f => ?_⟩
    · rw [abs_zero,densityBound,one_mul]
      refine Finset.prod_nonneg fun i _ => Real.rpow_nonneg ?_ _
      unfold neighborDistance
      exact Finset.le_inf' _ _ fun _ _ => norm_nonneg _
    simp [odd_zero he ho f]
  have hn : 2 ≤ n := by
    by_contra! hn
    have hn' : n = 1 := by omega
    exact ho (hn'.symm ▸ odd_one)
  obtain ⟨C,T,hC,ht,hb',hm⟩ := H n hn (Nat.not_odd_iff_even.mp ho)
  obtain ⟨S,p,hc,hp,ha,ht'⟩ := density_subsequence hn hl hu hC.le ht hb'
  have hcpt (f : Fin n → Test) (hf : ∀ i, HasCompactSupport (f i)) :
      (∫ φ, ∏ i, φ (f i) ∂ν) = ∫ x, (∏ i, f i (x i)) * S x := by
    have ht'' := (h.diagonal_products f hf).comp hp.tendsto_atTop
    exact tendsto_nhds_unique (ht''.congr fun k => hm (p k) f hf) (ht' f)
  refine ⟨S,hc,fun _ => ⟨C,hC,ha⟩,fun f => ?_⟩
  have hi := density_integrable hn hl hu hC.le hc ha f
  have hm' := (prod_moments hl.le hs h.exp hb f).2
  exact ⟨hi,tendsto_nhds_unique (hm'.congr fun j => hcpt (fun i => trunc j (f i))
    (fun i => trunc_cs _ _)) (density_trunc hc hi)⟩

theorem correlations (h : MomentLimit z ν) (hs : DScale Δ ν) (hb : LapBound ν)
    (he : Invariant ν flipTest) (hl : 0 < Δ) (hu : 2*Δ < 3) (H : FiniteDensities Δ z) :
    ∃ S, HasPointwiseCorrelations ν S ∧ NearestNeighborBound Δ S := by
  have := h.prob
  choose S hS using represented h hs hb he hl hu H
  exact ⟨S,⟨fun n => (hS n).1,fun n f => ((hS n).2.2 f).1,
    fun _ f => (prod_moments hl.le hs h.exp hb f).1,fun n f => ((hS n).2.2 f).2⟩,
    fun n => (hS n).2.1⟩

end
end ConformalPhi4.Point
