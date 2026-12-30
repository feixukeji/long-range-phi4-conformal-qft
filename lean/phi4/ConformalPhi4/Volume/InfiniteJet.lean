import ConformalPhi4.Volume.JetLimit

/-! Limit versions of (3.4) at the level of two-jets. Products in
the statement use the first and second Leibniz rules. -/
open Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Jet Classical

def jetSize (u : Fin 3 → ℂ) := ‖u 0‖ + ‖u 1‖ + ‖u 2‖/2
def jetTimes (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 0*v 0,u 1*v 0+u 0*v 1,u 2*v 0+2*(u 1*v 1)+u 0*v 2]

lemma component_mul {u v : ℝ → ℂ} (hu : D2at u 0) (hv : D2at v 0) :
    (fun j => component j (fun t => u t*v t)) =
      jetTimes (fun j => component j u) (fun j => component j v) := by
  funext j
  fin_cases j
  · rfl
  · exact (deriv_mul_ev hu hv).eq_of_nhds
  exact deriv2_mul hu hv

lemma component_size (u : ℝ → ℂ) :
    jetSize (fun j => component j u) = Jet.J u 0 := rfl

lemma component_distance {u v : ℝ → ℂ} (hu : D2at u 0) (hv : D2at v 0) :
    jetSize ((fun j => component j u) - (fun j => component j v)) = Jet.J (fun t => u t-v t) 0 := by
  rw [← component_size,funext (component_sub hu hv)]
  rfl

lemma continuous_size : Continuous jetSize := by unfold jetSize; fun_prop

lemma continuous_times : Continuous (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => jetTimes p.1 p.2) := by
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp [jetTimes] <;> fun_prop

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {f : Sm}
  {d : ℕ} {X Y : Finset Blk}
  (room : JetRoom A) (hc : A.Critical g m) (n : ℕ) (hf : ∀ b, C2 b f ≤ A.S.rg.t)
include room hc hf

theorem infinite_jet (hX : ∀ x ∈ X, x.lev = 0) :
    let u := jetLimit A g m n f X
    jetSize u ≤ 2^X.card ∧
    jetSize (u - ![1,0,0]) ≤ 2^X.card * (8/Real.log 2) * (vConstant P * ε + 6*endCost P ε) := by
  intro u
  have ht : Tendsto (fun s j => component j (plainLine A g m n f (window s) X)) atTop (𝓝 u) :=
    tendsto_pi_nhds.mpr (jet_limit room hc n hf hX)
  have hb (s) (hs : X ⊆ window s) := (plain_gas_jet room hc n hf (window_lev s)).single hs
  constructor
  · refine le_of_tendsto (continuous_size.continuousAt.tendsto.comp ht) ?_
    filter_upwards [window_eventually hX] with s hs
    exact (hb s hs).2.1
  refine le_of_tendsto (continuous_size.continuousAt.tendsto.comp (ht.sub_const ![1,0,0])) ?_
  filter_upwards [window_eventually hX] with s hs
  have he : (fun j => component j (fun _ => 1)) = ![1,0,0] := by
    funext j; fin_cases j <;> simp [component]
  change jetSize ((fun j => component j (plainLine A g m n f (window s) X)) - ![1,0,0]) ≤ _
  erw [← he,component_distance (hb s hs).1 (d2at_const 1 _)]
  exact (hb s hs).2.2

theorem infinite_jet_connected (hx : ∀ x ∈ X, x.lev = 0) (hy : ∀ x ∈ Y, x.lev = 0)
    (hd : Disjoint X Y) (hg : BlockGap X Y (d+1:ℝ)) :
    let u := jetLimit A g m n f
    jetSize (u (X ∪ Y) - jetTimes (u X) (u Y)) ≤
      2^(X.card+Y.card) * (8/Real.log 2) * (6*endCost P ε / 2^d) := by
  intro u
  let r := fun s => plainLine A g m n f (window s)
  have ht (Z) (hz : ∀ x ∈ Z, x.lev = 0) :
      Tendsto (fun s j => component j (r s Z)) atTop (𝓝 (u Z)) :=
    tendsto_pi_nhds.mpr (jet_limit room hc n hf hz)
  have hu := ht (X ∪ Y) (fun x h => (mem_union.mp h).elim (hx x) (hy x))
  have hv := continuous_times.continuousAt.tendsto.comp ((ht X hx).prodMk_nhds (ht Y hy))
  refine le_of_tendsto (continuous_size.continuousAt.tendsto.comp (hu.sub hv)) ?_
  filter_upwards [window_eventually hx,window_eventually hy] with s hs hq
  have H := plain_gas_jet room hc n hf (window_lev s)
  have h₁ : D2at (r s X) 0 := (H.single hs).1
  have h₂ : D2at (r s Y) 0 := (H.single hq).1
  change jetSize ((fun j => component j (r s (X ∪ Y))) -
    jetTimes (fun j => component j (r s X)) (fun j => component j (r s Y))) ≤ _
  erw [← component_mul h₁ h₂,component_distance (H.single (union_subset hs hq)).1 (h₁.mul h₂)]
  exact H.connected hs hq hd (bridge_length P.odd.pos (window_lev s) hs hq hg)

end
end ConformalPhi4.Volume
