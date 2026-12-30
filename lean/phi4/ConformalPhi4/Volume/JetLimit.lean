import ConformalPhi4.Volume.DerivativeRoot

/-! Limits of the two directional derivatives at zero. The limiting jet
is defined by these limits, without interchanging a derivative with a limit. -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS GasLog Jet Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} {f : Sm}
  {r s d : ℕ} {X Y Γ Λ : Finset Blk}

def component (j : Fin 3) (u : ℝ → ℂ) := ![u 0,deriv u 0,deriv (deriv u) 0] j

def jetLimit (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Sm) (X : Finset Blk) (j : Fin 3) :=
  limUnder atTop (fun s => component j (plainLine A g m n f (window s) X))

lemma component_sub {u v : ℝ → ℂ} (hu : D2at u 0) (hv : D2at v 0) (j : Fin 3) :
    component j (fun t => u t - v t) = component j u - component j v := by
  have he : deriv (fun t => u t - v t) =ᶠ[𝓝 0] fun t => deriv u t - deriv v t := by
    filter_upwards [hu.1,hv.1] with t h₁ h₂ using deriv_fun_sub h₁ h₂
  fin_cases j
  · rfl
  · exact he.eq_of_nhds
  exact he.deriv_eq.trans (deriv_fun_sub hu.2 hv.2)

lemma component_dist {u v : ℝ → ℂ} (hu : D2at u 0) (hv : D2at v 0) (j : Fin 3) :
    dist (component j u) (component j v) ≤ 2 * Jet.J (fun t => u t-v t) 0 := by
  rw [dist_eq_norm,← component_sub hu hv]
  have h := le_mul_of_one_le_left (J_nonneg (fun t => u t-v t) 0) (one_le_two (α := ℝ))
  fin_cases j
  · exact (norm_le_J (fun t => u t-v t) 0).trans h
  · exact (norm_deriv_le_J (fun t => u t-v t) 0).trans h
  exact norm_deriv2_le_J (fun t => u t-v t) 0

variable (room : JetRoom A) (hc : A.Critical g m) (n : ℕ) (hf : ∀ b, C2 b f ≤ A.S.rg.t)
include room hc hf

theorem jet_boundary (hΛ : ∀ x ∈ Λ, x.lev = 0) (hΓ : Γ ⊆ Λ) (hx : X ⊆ Γ)
    (hd : Buffered (Tch P.L) Λ Γ X d) (j : Fin 3) :
    dist (component j (plainLine A g m n f Λ X)) (component j (plainLine A g m n f Γ X)) ≤
      8 * boundaryCost P ε X d := by
  have h := plain_gas_jet room hc n hf hΛ
  refine (component_dist (h.single (hx.trans hΓ)).1 ((h.restrict hΓ).single hx).1 j).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.boundary hΓ hx hd) zero_le_two).trans_eq
    (by unfold boundaryCost; ring)

theorem jet_limit (hX : ∀ x ∈ X, x.lev = 0) (j : Fin 3) :
    Tendsto (fun s => component j (plainLine A g m n f (window s) X)) atTop
      (𝓝 (jetLimit A g m n f X j)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  rw [Metric.cauchySeq_iff]
  intro e he
  obtain ⟨r,hr⟩ := (window_eventually hX).exists
  obtain ⟨d,hd⟩ := ((boundary_vanish P ε X).eventually
    (gt_mem_nhds (div_pos he (by norm_num : (0:ℝ)<16)))).exists
  let s := r+d+1
  have h (k : ℕ) (hk : s ≤ k) :
      dist (component j (plainLine A g m n f (window k) X))
        (component j (plainLine A g m n f (window s) X)) < e/2 :=
    (jet_boundary room hc n hf (window_lev _) (window_mono hk)
      (hr.trans (window_mono (by unfold s; omega)))
      (window_buffer P.odd.pos (window_lev _) hr (d := d) le_rfl) j).trans_lt (by linarith)
  exact ⟨s,fun i hi k hk => (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (h i hi) (h k hk)).trans_eq (add_halves _))⟩

theorem jet_value (hX : ∀ x ∈ X, x.lev = 0) :
    jetLimit A g m n f X 0 = (rInfinite A g m n X : ℂ) := by
  refine tendsto_nhds_unique (jet_limit room hc n hf hX 0) ?_
  have hh := (Complex.continuous_ofReal.tendsto _).comp (window_limit room.toTerminalRoom hc n hX)
  refine hh.congr fun s => ?_
  have hv (l) : vPath A g m n f l 0 = zeroV A g m n := by
    simp only [vPath,zero_mul,setIntegral_const,Measure.real,cb_vol,ENNReal.toReal_one,one_smul]
    rfl
  have hk (Y) : plainPath A g m n f Y 0 = plainK A g m n Y := by
    rw [plainPath,zero_smul,evalData,map_zero]; rfl
  change (plainRatio A g m n (window s) X : ℂ) = lineRatio _ _ _ _ _ 0
  simp only [lineRatio,hv,hk,plainRatio]

theorem jet_extra_limit (hΓ : ∀ x ∈ Γ, x.lev = 0) (hx : X ⊆ Γ)
    (hd : ∀ Λ, (∀ x ∈ Λ, x.lev = 0) → Γ ⊆ Λ → Buffered (Tch P.L) Λ Γ X d)
    (hs : ∀ x ∈ Γ, C2 x.pos f = 0) :
    ‖jetLimit A g m n f X 1‖ + ‖jetLimit A g m n f X 2‖/2 ≤
      2^X.card * (8/Real.log 2) * (6*endCost P ε/2^d) := by
  have hu := jet_limit room hc n hf (fun x h => hΓ x (hx h))
  refine le_of_tendsto ((hu 1).norm.add ((hu 2).norm.div_const 2)) ?_
  filter_upwards [window_eventually hΓ] with s hu
  exact plain_extra_root room hc n hf (window_lev _) hu hx (hd _ (window_lev _) hu) hs

end
end ConformalPhi4.Volume
