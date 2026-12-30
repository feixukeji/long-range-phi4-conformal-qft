import ConformalPhi4.Point.Compactness
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! 去体积时无需全局的点界或模连续性。对固定 k 和任意固定有界窗，
只需 q 足够大后成立。允许 q 的阈值依赖 k 与窗口。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Point
noncomputable section
set_option maxHeartbeats 800000

variable {X : Type} [MetricSpace X] {F : ℕ → ℕ → X → ℝ} {B : X → ℝ}

def WindowContinuity (F : ℕ → ℕ → X → ℝ) : Prop :=
  ∀ x : X, ∀ e > (0:ℝ), ∃ d > (0:ℝ), ∀ k, ∀ᶠ q in atTop,
    ∀ y : X, dist y x < d → dist (F k q x) (F k q y) ≤ e

theorem window_limit [TopologicalSpace.SeparableSpace X] (he : WindowContinuity F)
    (hb : ∀ k x, ∀ᶠ q in atTop, |F k q x| ≤ B x) :
    ∃ S : ℕ → X → ℝ, Equicontinuous S ∧ (∀ k x, |S k x| ≤ B x) ∧
      ∀ k, ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ x, Tendsto (fun i => F k (p i) x) atTop (𝓝 (S k x)) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hh (k : ℕ) (x : X) : ∃ s, |s| ≤ B x ∧
      Tendsto (fun q => F k q x) (u : Filter ℕ) (𝓝 s) := by
    let v := u.map fun q => F k q x
    have hv : Icc (-(B x)) (B x) ∈ v :=
      ((hb k x).filter_mono hu).mono fun _ h => abs_le.mp h
    obtain ⟨s,hs,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' v hv
    exact ⟨s,abs_le.mpr hs,ht⟩
  choose S hS ht using hh
  have hmod (x : X) (e : ℝ) (hp : 0 < e) :
      ∃ d > (0:ℝ), ∀ y, dist y x < d → ∀ k, dist (S k x) (S k y) ≤ e ∧
        ∀ᶠ q in atTop, dist (F k q x) (F k q y) ≤ e := by
    obtain ⟨d,hd,h⟩ := he x e hp
    refine ⟨d,hd,fun y hy k => ?_⟩
    have hq := (h k).mono (fun q h' => h' y hy)
    exact ⟨le_of_tendsto ((ht k x).dist (ht k y)) (hq.filter_mono hu),hq⟩
  refine ⟨S,fun x => Metric.equicontinuousAt_iff.mpr (fun e hp => ?_),hS,fun k => ?_⟩
  · obtain ⟨d,hd,h⟩ := hmod x (e/2) (by positivity)
    exact ⟨d,hd,fun y hy k => (h y hy k).1.trans_lt (by linarith)⟩
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense X
  let _ : Countable D := hD.to_subtype
  let T := fun q => fun x : D => F k q x
  have hv : Tendsto T (u : Filter ℕ) (𝓝 (fun x : D => S k x)) :=
    tendsto_pi_nhds.mpr fun x => ht k x
  obtain ⟨p,hp,hp'⟩ := (hv.mapClusterPt.mono hu).tendsto_subseq
  refine ⟨p,hp,fun x => Metric.tendsto_nhds.mpr fun e he => ?_⟩
  obtain ⟨d,hpos,h⟩ := hmod x (e/3) (by positivity)
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp (hd x) d hpos
  obtain ⟨h₁,h₂⟩ := h y (by rwa [dist_comm]) k
  have h₃ : Tendsto (fun i => F k (p i) y) atTop (𝓝 (S k y)) :=
    tendsto_pi_nhds.mp hp' ⟨y,hy⟩
  filter_upwards [hp.tendsto_atTop.eventually h₂,
    Metric.tendsto_nhds.mp h₃ (e/3) (by positivity)] with i hi hi'
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ (F k (p i) y) (S k y) _).trans_lt (by linarith)

end
end ConformalPhi4.Point
