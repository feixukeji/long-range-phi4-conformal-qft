import ConformalPhi4.Volume.Polar
import ConformalPhi4.Volume.JetTail

/-! A two-jet limit on each diagonal yields all mixed limits. -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} {X Y R : Finset Blk} {f : Sm}
open Jet

def jetConverges (F : ℕ → Sm → ℂ) (f : Sm) (u : Fin 3 → ℂ) :=
  Tendsto (fun s j => component j (fun t : ℝ => F s (t • f))) atTop (𝓝 u)

theorem jetBound_of_tail {F : ℕ → Sm → ℂ} {M : ℝ}
    (hs : ∀ r, PlaneSmooth (F r)) (hn : 0 ≤ M)
    (hb : ∀ f, InRange R f → ∃ u, jetConverges F f u ∧ jetTail u ≤ M) :
    Limit.JetBound F R (3*M) := by
  intro u hu
  obtain ⟨x,hx,hu'⟩ := hb u (dir_range hu)
  have h₁ := tendsto_pi_nhds.mp hx 1
  have h₂ : Tendsto (fun r => lineSecond (F r) u) atTop (𝓝 (x 2)) := tendsto_pi_nhds.mp hx 2
  unfold jetTail at hu'
  refine ⟨⟨_,h₁,by linarith [norm_nonneg (x 2)]⟩,fun v hv => ?_⟩
  obtain ⟨y,hy,hv'⟩ := hb v (dir_range hv)
  obtain ⟨z,hz,hz'⟩ := hb (u+v) (range_add hu hv)
  have h₃ : Tendsto (fun r => lineSecond (F r) v) atTop (𝓝 (y 2)) := tendsto_pi_nhds.mp hy 2
  have h₄ : Tendsto (fun r => lineSecond (F r) (u+v)) atTop (𝓝 (z 2)) := tendsto_pi_nhds.mp hz 2
  refine ⟨_,(((h₄.sub h₂).sub h₃).div_const 2).congr fun r => (polar (hs r) u v).symm,?_⟩
  rw [norm_div,Complex.norm_ofNat]
  unfold jetTail at hv' hz'
  linarith [norm_sub_le (z 2) (x 2),norm_sub_le (z 2 - x 2) (y 2),
    norm_nonneg (x 1),norm_nonneg (y 1),norm_nonneg (z 1)]

variable (room : JetRoom A) (hc : A.Critical g m) (n : ℕ)
include hc room

lemma box_jet_limit (hx : Limit.Layer X) (hf : InRange R f) :
    jetConverges (Limit.boxRatio A g m n X) f (jetLimit A g m n f X) := by
  unfold jetConverges
  simp only [box_line hc]
  exact tendsto_pi_nhds.mpr (jet_limit room hc n (hf.radius A) hx)

lemma pair_jet_limit (hx : Limit.Layer X) (hy : Limit.Layer Y) (hf : InRange R f) :
    let u := jetLimit A g m n f
    jetConverges (Limit.connected A g m n X Y) f (u (X ∪ Y) - jetTimes (u X) (u Y)) := by
  intro u
  have ht (Z) (hz : Limit.Layer Z) :
      Tendsto (fun s j => component j (plainLine A g m n f (window s) Z)) atTop (𝓝 (u Z)) :=
    tendsto_pi_nhds.mpr (jet_limit room hc n (hf.radius A) hz)
  have hu := ht (X ∪ Y) (fun x h => (mem_union.mp h).elim (hx x) (hy x))
  have hv := continuous_times.continuousAt.tendsto.comp ((ht X hx).prodMk_nhds (ht Y hy))
  refine (hu.sub hv).congr' ?_
  filter_upwards [window_eventually hx,window_eventually hy] with s hs hq
  have H := plain_gas_jet room hc n (hf.radius A) (window_lev s)
  have e (Z) (t : ℝ) := congrFun (box_line hc n s Z f) t
  simp only [Limit.connected,e,plainLine,Function.comp_apply]
  rw [← component_mul (H.single hs).1 (H.single hq).1]
  exact (funext (component_sub (H.single (union_subset hs hq)).1
    ((H.single hs).1.mul (H.single hq).1))).symm

end
end ConformalPhi4.Volume
