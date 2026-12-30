import ConformalQFT.BridgeApproximation

/-! The limit after a fixed number of marked steps. Its dependence
on the incoming covariance disappears as the prefix length grows. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh (low uncut)
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] RG.Shell.step Dg Volume.fibreLoss plain series

section
variable {L : ℕ} [NeZero L] {ε b m : ℝ} {C U : Sm} {f : Test} {w w' : ℕ → ℂ}

lemma Approximation.transfer (h : Approximation L ε b m C U 0 f w)
    (h' : Approximation L ε b m C U 1 f w') {z : ℂ} (ht : Tendsto w' atTop (𝓝 z)) :
    Tendsto w atTop (𝓝 z) := by
  obtain ⟨v,e,_,_,hv,he,hr⟩ := h
  obtain ⟨v',e',_,_,hv',he',hr'⟩ := h'
  have hh (i : ℕ) : ‖w i-w' i‖ ≤ e i + e' i := by
    have h₁ : Tendsto (fun n => v (n+1) i) atTop (𝓝 (w i)) :=
      (hv i).comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto (h₁.sub (hv' i)).norm
      (Eventually.of_forall fun n => (hr (n+1) i).compare (hr' n i))
  have hlim := he.add he'
  rw [zero_add] at hlim
  have hnorm := squeeze_zero (fun _ => norm_nonneg _) hh hlim
  have hsub : Tendsto (fun i => w i-w' i) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa only [sub_zero] using hnorm
  have hs := hsub.add ht
  simpa only [sub_add_cancel,zero_add] using hs

lemma Approximation.uniform (h : Approximation L ε b m C U 0 f w) :
    ∃ M ≥ (0:ℝ), ∀ n i : ℕ, ∃ z : ℂ, ‖z‖ ≤ M ∧ Near L ε n (n+(i+1)) b m C U f z M := by
  obtain ⟨v,e,M,hM,_,he,hr⟩ := h
  obtain ⟨R,hR⟩ := he.bddAbove_range
  refine ⟨max M R,((norm_nonneg _).trans (hM 0 0)).trans (le_max_left ..),fun n i =>
    ⟨_,(hM n i).trans (le_max_left ..),?_⟩⟩
  have hi : e i ≤ max M R := (hR (Set.mem_range_self i)).trans (le_max_right ..)
  filter_upwards [hr n i] with a ha _
  obtain ⟨γ,hγ,hv⟩ := ha
  exact ⟨γ,hγ,hv.trans hi⟩

end

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
    {ε b m T : ℝ} (A : D.Dynamics P ε) [NeZero P.L] {s : ℕ} {C : Sm}
    {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ z, 1/128 ≤ ‖z‖ → u z = 0)
    (h : Estimates A T) (hpass : Convergent A)

def Shifted (U : Sm) (u : R3 → ℝ) (ε : ℝ) (f : Test) (V : Sm) :=
  ∀ z, DCutoff.eval V z = ∫ y, (uncut (power ε) u y - DCutoff.eval U y) * f (z-y)

lemma Shifted.unique {U : Sm} {u : R3 → ℝ} {f : Test} {V V' : Sm}
    (h : Shifted U u ε f V) (h' : Shifted U u ε f V') : V = V' := by
  apply Subtype.ext
  funext y
  exact (h (DCutoff.euclid y)).trans (h' (DCutoff.euclid y)).symm

include hB hF hn hu hz h hpass in
theorem series_limit (hb : 0 < b)
    (I J : A.S.rg.Shell) (hi : I.D.Cp = I.D.C) (hj : J.D.C = I.D.C) (hj' : J.D.Cp = A.J.D.C)
    (x : ℕ → A.S.rg.Point) (hx : Trajectory A I x)
    (hp : ∀ n, More A b m C (n+s) (x n) I.D.C)
    (hy : ∀ i, A.S.rg.size (J.flow.f (x i)) ≤ 1/4)
    (v : A.S.rg.Point) (hv : Tendsto (fun n => A.S.rg.size (x n-v)) atTop (𝓝 0))
    (hc : ∀ z : R3, 1 < ‖z‖ → DCutoff.eval C z = low F (power ε) z)
    (hd : ∀ z : R3, 1 < ‖z‖ → DCutoff.eval I.D.C z = low F (power ε) z)
    (f : Test) (hf : HasCompactSupport f) :
    ∃ V, Shifted I.D.C u ε f V ∧ ∀ᶠ r : ℕ in atTop,
      Approximation P.L ε b m C A.J.D.C s f (series A I v (Volume.window r) f V) := by
  obtain ⟨H,V,he,hV,hconf,hr,hvar⟩ := shift_limit hB hF hn A.S.small.range
    (by exact_mod_cast P.L1 : 1 < P.L) hu hz C I.D.C hc hd f hf
  have hs := tendsto_add_atTop_nat s
  have ht : Tendsto (fun n => factor f (H (n+s))) atTop (𝓝 (factor f V)) :=
    ((hvar.div_const 2).rexp).comp hs
  refine ⟨V,hV,?_⟩
  filter_upwards [hconf] with r hwin
  exact approximate A h hb I J hi hj hj' x hx hp hy v (hpass I x v hx hv)
    (Limit.blocks_poly P.odd.pos r) hf hwin.2.2 (fun n => H (n+s)) V
    (fun n => hwin.1 _) (fun n => he _) (fun X => (hr X).comp hs) ht

omit [NeZero P.L] in
lemma trajectory (y : A.S.rg.Point) (hy : A.stays y) :
    Trajectory A A.J (fun n => A.J.flow.f^[n] y) :=
  fun n => ⟨hy n,(Function.iterate_succ_apply' A.J.flow.f n y).symm⟩

omit [NeZero P.L] in
lemma reference_start {g μ : ℝ} (hc : A.Critical g μ) : Start A A.J g μ (A.path g μ) := by
  refine ⟨rfl,trajectory A _ hc.1,fun n =>
    ⟨(hc.2.1 n).trans (mul_le_mul_of_nonneg_right (by norm_num) A.S.rg.ap.le),?_⟩⟩
  simpa only [Real.rpow_two] using hc.2.2.1 n

include hB hF hn hu hz h hpass in
theorem reference_series {g μ : ℝ} {ν : ConformalQFT.Law}
    (hd : ∀ z : R3, 1 < ‖z‖ → DCutoff.eval A.J.D.C z = low F (power ε) z)
    (hg : 0 < g) (hc : A.Critical g μ) (hν : D.IsLimit (dim ε) g μ P.L ν)
    (v : A.S.rg.Point) (hv : Tendsto (fun n => A.S.rg.size (A.path g μ n-v)) atTop (𝓝 0))
    (f : Test) (hf : HasCompactSupport f) {V : Sm} (hV : Shifted A.J.D.C u ε f V) :
    ∀ᶠ r : ℕ in atTop, Tendsto (series A A.J v (Volume.window r) f V) atTop
      (𝓝 ((∫ φ, Real.exp (φ f) ∂ν : ℝ):ℂ)) := by
  have hstart := reference_start A hc
  have hp := prefix_late A hg h.2.2.2.1 h.2.2.1.toRoom A.next hstart
  have hy (i) : A.S.rg.size (A.J.flow.f (A.path g μ i)) ≤ 1/4 := by
    rw [(hstart.2.1 i).2]; exact (hstart.2.1 _).1
  have H := series_limit A hB hF hn hu hz h hpass (s := 0) hg A.J A.J A.next rfl A.next
    _ hstart.2.1 hp hy v hv hd hd
  have hh (g' : Test) (hg' : HasCompactSupport g') :
      ∃ M ≥ (0:ℝ), ∀ n i : ℕ, ∃ z : ℂ, ‖z‖ ≤ M ∧
        Near P.L ε n (n+(i+1)) g μ A.J.D.C A.J.D.C g' z M := by
    obtain ⟨_,_,hr⟩ := H g' hg'
    exact hr.exists.choose_spec.uniform
  obtain ⟨V',he,hlim⟩ := H f hf
  rw [he.unique hV] at hlim
  filter_upwards [hlim] with r hr
  obtain ⟨z,e,_,_,hz,he,hr⟩ := hr
  exact physical A hg hν hh f hf hz he hr

end
end ConformalQFT.Lattice.Bridge
