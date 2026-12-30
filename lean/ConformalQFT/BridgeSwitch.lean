import ConformalQFT.BridgePrefix

/-! The same bare integral can be evaluated by switching at either
endpoint. Two translations of the terminal field control the mass of
every admissible initial segment of the early-switch orbit. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (periodic_zero TerminalRoom Room shrink)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local irreducible] RG.Shell.step Dg Volume.fibreLoss

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D U : DCutoff}
    {ε b m : ℝ} (A : D.Dynamics P ε) [NeZero P.L]
    {I J : A.S.rg.Shell} {x : ℕ → A.S.rg.Point} {y : A.S.rg.Point}
    {C : Sm} {n : ℕ} {K : Family}

def More (b m : ℝ) (C : Sm) (n : ℕ) (y : A.S.rg.Point) (V : Sm) :=
  ∃ K, Prefix A b m C n y V K

lemma More.step (hb : 0 < b) (hv : Available P ε) (hr : Room A)
    (h : More A b m C n y J.D.C) (hy : A.S.rg.size y ≤ 1/4) :
    More A b m C (n+1) (J.flow.f y) J.D.Cp := by
  obtain ⟨K,hK⟩ := h
  exact ⟨_,Prefix.append A J hb hv hr (hy.trans (by norm_num)) hK⟩

lemma prefix_bare (h : Start A I b m x) : More A b m I.D.C 0 (x 0) I.D.C :=
  ⟨_,h.1.symm ▸ prefix_zero A b m I.D.C⟩

lemma prefix_late (hb : 0 < b) (hv : Available P ε) (hr : Room A)
    (hl : I.D.Cp = I.D.C) (h : Start A I b m x) (k : ℕ) :
    More A b m I.D.C k (x k) I.D.C := by
  induction k with
  | zero => exact prefix_bare A h
  | succ k ih =>
    have hu := More.step A (J := I) hb hv hr ih (h.2.1 k).1
    rwa [(h.2.1 k).2,hl] at hu

lemma prefix_last (hb : 0 < b) (hv : Available P ε) (hr : Room A)
    (hl : Links A I J) (h : Start A I b m x) (k : ℕ) :
    More A b m I.D.C (k+1) (J.flow.f (x k)) A.J.D.C := by
  rw [← hl.2.2]
  exact More.step A hb hv hr (hl.2.1.symm ▸ prefix_late A hb hv hr hl.1 h k) (h.2.1 k).1

lemma prefix_early (hb : 0 < b) (hv : Available P ε) (hr : Room A)
    (hl : Links A I J) (h : Start A I b m x) (k : ℕ)
    (hs : ∀ i ≤ k, A.S.rg.size (earlyPath A J x i) ≤ 1/4) :
    More A b m I.D.C (k+1) (earlyPath A J x k) A.J.D.C := by
  induction k with
  | zero => exact prefix_last A hb hv hr hl h 0
  | succ k ih =>
    have hu := More.step A (J := A.J) hb hv hr (ih (fun i hi => hs i (by omega))) (hs k (by omega))
    rw [A.next] at hu
    unfold earlyPath
    rw [Function.iterate_succ_apply']
    exact hu

theorem measured_prefix (hr : TerminalRoom A) (h : Prefix A b m C n y A.J.D.C K)
    (hy : A.S.rg.size y ≤ 1/4) (U : DCutoff) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∃ γ, BandLaw P.L ε n C A.J.D.C a γ ∧
      Measured A y U (fun t =>
        (∫ ζ, bare b m ((C:E3 → ℝ) 0) (a*P.L^n) (shrink A n (UV.probeAt U t a)+ζ) ∂γ) /
        ∫ ζ, bare b m ((C:E3 → ℝ) 0) (a*P.L^n) ζ ∂γ) := by
  filter_upwards [eventually_ge_atTop 29,UV.probe_reg U 1 P.κp.le,
    UV.probe_reg U 2 P.κp.le] with a ha h₁ h₂ _
  obtain ⟨γ,z,hγ,hz,he⟩ := h.2.2 a ha
  obtain ⟨hk,hk'⟩ := h.1 a ha
  refine ⟨γ,hγ,fun t ht => ?_⟩
  have he₀ := he 0 (Volume.periodic_zero a)
  simp only [map_zero,zero_add] at he₀
  dsimp only
  rw [he _ (UV.probe_periodic a U t),he₀,mul_div_mul_left _ _ hz]
  exact measure_probe A y ha (hy.trans (by norm_num)) hr hk hk' U t (by
    rcases ht with rfl|rfl
    · exact h₁
    exact h₂)

theorem stays (hb : 0 < b) (hv : Available P ε) (hr : TerminalRoom A)
    (hl : Links A I J) (h : Start A I b m x)
    (hu : ∃ z, U.g z ≠ 0) (hs : Narrow P U ε) :
    A.stays (J.flow.f (x 0)) := by
  apply stay_of_measurements A hu hs h
  intro n hn
  obtain ⟨_,he⟩ := prefix_early A hb hv hr.toRoom hl h n hn
  obtain ⟨_,ht⟩ := prefix_last A hb hv hr.toRoom hl h n
  have ht' := switch_size A J h hs.1 hs.2.1 n
  obtain ⟨a,ha,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((measured_prefix A hr he (hn n le_rfl) U).and (measured_prefix A hr ht ht' U))).exists
  let _ : NeZero a := ⟨ha.ne'⟩
  obtain ⟨γ,hγ,hz⟩ := h₁
  obtain ⟨μ,hμ,hw⟩ := h₂
  rw [Periodic.unique hμ hγ] at hw
  exact ⟨_,hz,hw⟩

end
end ConformalQFT.Lattice.Bridge
