import ConformalQFT.WeakPath

/-! The joint limits at all integer offsets solve the same autonomous
continuum equations, with the common weighted kernel. -/
namespace ConformalQFT.Lattice.Moving
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Mesh
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] sites meshPotential BMS.potential Q.weighted localQ

variable {L : ℕ} {ε κ c : ℝ}

def transition (ho : Odd L) (ε : ℝ) (D : Cov) (P : Measure Sm) (r : WeightedKernels)
    (v : StepInput 6 (by decide)) : StepInput 6 (by decide) :=
  let y := concreteStep L ho (scalingDimension ε) D P id r v
  { y with R := relabelRemainder L 0 1 y.R }

lemma Bulk.positive {s : Stage} {v : Bulk} (hv : v.InRange s) (hf : 1/4*s.q < s.x) :
    0 < v.g.re := by
  have h := (Complex.abs_re_le_norm _).trans hv.2.2.1
  rw [Complex.sub_re,Complex.ofReal_re] at h
  linarith [(abs_le.mp h).1]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (ho : Odd L) (hl : 1 < (L:ℝ))
    {w : WeightedKernels} (hw : RepresentsKernel F (power ε) u w)
    {r : WeightedKernels} (hv : CovarianceKernels L ε (continuumCov F (power ε)) r)
    {P : Measure Sm} [IsProbabilityMeasure P]
    (hP : Shell.Gaussian (Shell.limitKernel F (power ε) (Ioc 1 L)) P)

include hu hz he ho hl hw hv hP in
theorem transition_limit (hk : κ ∈ Ioc 0 (patch_cost hs hr hB hF hn).choose)
    (hk' : κ ∈ Ioc 0 (probe_limit hs hr hB hF hn).choose)
    {ι : Type} {l : Filter ι} [l.NeBot] {k : ι → ℕ} (ht : Tendsto k l atTop)
    {N g m : ℝ} {v : Bulk} (hp : 0 < v.g.re) :
    let S := actual hs hn ho he κ c
    let D := continuumCov F (power ε)
    let V := transition ho ε D P r (v.input w)
    1 ≤ (S.late 0).h → S.CriticalOrbit N g m → v.InRange (S.late 0) →
    Approaches l (fun i => S.run g m (k i)) v →
    Tendsto (fun i => (S.run g m (k i+1)).g) l (𝓝 V.g) ∧
    Tendsto (fun i => (S.run g m (k i+1)).m) l (𝓝 V.m) ∧
    V.w = w ∧ ∀ X φ, Tendsto (fun i => (S.run g m (k i+1)).R X φ) l (𝓝 (V.R X φ)) := by
  intro S D V hh hcrit hbox H
  let s := power ε
  let d := (3-2*s)/2
  let U (i) := S.run g m (k i)
  let μ (i) := S.P (k i)
  let Y (i) := meshStep F s ho (k i) (μ i) (U i)
  let Y' := concreteStep L ho d D P id r (v.input w)
  have hd : d = scalingDimension ε := Mesh.Contour.dimension _
  have hy : V = {Y' with R := relabelRemainder L 0 1 Y'.R} := by
    unfold Y'
    rw [hd]
    rfl
  have hr' : Y'.w = w := by
    unfold Y'
    rw [hd]
    exact weighted_fixed hu hz he rfl hl.le hw hv
  have ha := (probe_limit hs hr hB hF hn).choose_spec.2 κ hk' ho hl he hh hP ht hcrit hbox H
  let b (i) := probes (U i) (μ i) ((L:ℝ)^(-(2*d))*Shell.covariance F s d L (k i+1) 0)
  have hb : ∀ X, IsPoly L 0 X → ∀ j, Tendsto (fun i => b i X j)
      l (𝓝 (continuumProbe F s L P v X j)) := by
    simpa only [b,U,μ,hd,Mesh.Contour.ct,Mesh.Contour.cov] using ha
  have hgm := coupling_limit hB hF hn (power_interval he) hl ht H.1 H.2.1 hb
  have hg : Tendsto (fun i => (Y i).g) l (𝓝 Y'.g) := hgm.fst_nhds
  have hm : Tendsto (fun i => (Y i).m) l (𝓝 Y'.m) := hgm.snd_nhds
  have ht' : ∀ᶠ i in l, (S.late (k i)).Ball (1/4) (U i) := ht.eventually hcrit.2.2.2
  have hU : ∀ᶠ i in l, (U i).w = orbitKernel F s L (k i) := ht'.mono fun _ h => h.1.1
  let t := S.late 0
  have hR : ∀ᶠ i in l, SupportedOnPolymers L 0 (U i).R ∧
      ∀ X, IsPoly L 0 X → WeakJet.Bounded t.h κ (1/4*t.f) ((U i).R X) := by
    filter_upwards [ht'] with i hi
    exact ⟨hi.1.2.1,fun X hx => ⟨hi.1.2.2.2 X hx,
      (le_polymerNorm ho.pos le_rfl hx _).trans hi.2.2.2.1⟩⟩
  have hC : 0 ≤ 1/4*t.f := mul_nonneg (by norm_num) (Stage.f_pos (s := t) he.1).le
  have hlim (Z : Finset Blk) (hZ : IsPoly L 1 Z) (φ : Patch Z) :
      Tendsto (fun i => (Y i).R Z φ) l (𝓝 (Y'.R Z φ)) := by
    have hpath := path_limit hs hr hB hF hn hu hz he ho hl hw hP ht H hp hU hC hR
      hbox.2.2.2.2.1.support (tendsto_const_nhds (x := φ)) hk ha
    have hq := weighted_q_limit hB hF hn hu hz (power_interval he) ho hl hw
      ((tendsto_add_atTop_nat 1).comp ht) hZ (tendsto_const_nhds (x := φ)) hg hm
    have heq (i) : (Y i).R Z φ = Step.path F s ho (k i) (μ i) (U i) 1 Z φ -
        Q.weighted (L^(k i+1)) L 1 (Y i).g (Y i).m (Shell.covariance F s d L (k i+1))
          (Y i).w φ := by rw [pow_succ]; rfl
    have heq' : Y'.R Z φ = concreteK L ho d D P id (v.input w) Z φ -
        localQ L 1 Y'.g D.Cp w φ * Complex.exp (-BMS.potential univ Y'.g Y'.m (D.Cp 0) φ) := by
      conv_rhs => arg 2; rw [← hr']
      rfl
    rw [heq']
    refine (hpath.sub hq).congr' ?_
    filter_upwards [hU] with i hi
    rw [heq,show (Y i).w = _ from meshStep_kernel hB hF hn (power_interval he) ho _ (μ i) hi]
    rfl
  rw [hy]
  simp only [System.run]
  refine ⟨hg,hm,hr',fun X φ => ?_⟩
  change Tendsto (fun i => relabelRemainder L 0 1 (Y i).R X φ) l
    (𝓝 (relabelRemainder L 0 1 Y'.R X φ))
  unfold relabelRemainder
  split
  next hx => exact hlim _ (isPoly_blockAtLayer ho.pos hx) _
  exact tendsto_const_nhds

include hu hz he ho hl hw hv hP in
theorem two_sided (hk : κ ∈ Ioc 0 (patch_cost hs hr hB hF hn).choose)
    (hk' : κ ∈ Ioc 0 (probe_limit hs hr hB hF hn).choose)
    {ι : Type} {U : Ultrafilter ι} {k : ι → ℕ} (ht : Tendsto k (U : Filter ι) atTop)
    {N g m : ℝ} :
    let S := actual hs hn ho he κ c
    1 ≤ (S.late 0).h → 1/4*(S.late 0).q < (S.late 0).x → S.CriticalOrbit N g m →
    ∃ v : ℤ → Bulk, ∀ j, (v j).InRange (S.late 0) ∧
      Approaches (U : Filter ι) (fun i => S.run g m (System.offset (k i) j)) (v j) ∧
      transition ho ε (continuumCov F (power ε)) P r ((v j).input w) = (v (j+1)).input w := by
  intro S hh hg hcrit
  obtain ⟨v,H⟩ := System.offsets hcrit he.1 hh hk.1.le ht
  refine ⟨v,fun j => ⟨(H j).1,(H j).2,?_⟩⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := transition_limit hs hr hB hF hn hu hz he ho hl hw hv hP hk hk'
    ((System.offset_top j).comp ht) (Bulk.positive (H j).1 hg) hh hcrit (H j).1 (H j).2
  have hstep := ht.eventually (System.offset_succ j)
  have H' := (H (j+1)).2
  have g₁ := tendsto_nhds_unique h₁ (H'.1.congr' (hstep.mono fun i hi => by
    simp only [Function.comp_apply,hi,S]))
  have g₂ := tendsto_nhds_unique h₂ (H'.2.1.congr' (hstep.mono fun i hi => by
    simp only [Function.comp_apply,hi,S]))
  let y := transition ho ε (continuumCov F (power ε)) P r ((v j).input w)
  have g₄ : y.R = (v (j+1)).R := by
    funext X φ
    exact tendsto_nhds_unique (h₄ X φ) (((H'.2.2 X).value tendsto_id tendsto_const_nhds).congr'
      (hstep.mono fun i hi => by simp only [id_eq,Function.comp_apply,hi,S]))
  change y = _
  exact (show y = ⟨y.g,y.m,y.w,y.R⟩ from rfl).trans
    (congrArg₂ (fun g m => StepInput.mk (σ := 6) (hσ := by decide) g m y.w y.R) g₁ g₂ |>.trans
      (congrArg₂ (StepInput.mk (v (j+1)).g (v (j+1)).m) h₃ g₄))

end
end ConformalQFT.Lattice.Moving
