import ConformalQFT.TwistPassInitial

/-! Actual input activities at an arbitrary diverging depth. The
late quarter-box bounds supply the needed domination of translated
remainders. No rate of convergence of the bulk is used. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] sites meshPotential BMS.potential Q.weighted localQ
  System.run Shell.covariance Shell.fluctuation

variable {κ α ε c : ℝ} {L : ℕ} {k : ℕ → ℕ} {v : Bulk}

lemma approach_comp {U : ℕ → Moving.State} (h : Approaches atTop U v)
    (ht : Tendsto k atTop atTop) :
    Approaches atTop (fun n => U (k n)) v := by
  refine ⟨h.1.comp ht,h.2.1.comp ht,fun X j hj x w => ?_⟩
  exact (h.2.2 X j hj x w).comp ((ht.comp tendsto_fst).prodMk tendsto_snd)

lemma block_limit {H : ℕ → ℕ} (ho : ∀ i, Odd (H i)) (ht : Tendsto H atTop atTop)
    {g m : ℕ → ℂ} {g' m' : ℂ} {b : ℕ → ℝ} {b' : ℝ}
    (hg : Tendsto g atTop (𝓝 g')) (hm : Tendsto m atTop (𝓝 m')) (hb : Tendsto b atTop (𝓝 b'))
    (x : Blk) :
    Moves (fun n φ => blockWeight (H n) (g n) (m n) (b n) φ x)
      (fun φ => Complex.exp (-BMS.potential univ g' m' b' (restrict {x} φ))) := by
  intro r hr φ ψ hφ
  exact (potential_limit (H := H ∘ r) (fun i => ho (r i)) (ht.comp hr) (hφ {x})
    (hg.comp hr) (hm.comp hr) (hb.comp hr)).neg.cexp

lemma block_bound {H : ℕ → ℕ} (ho : ∀ i, Odd (H i)) (hk : 0 < κ) (ha : 0 < α)
    {g m : ℕ → ℂ} {g' m' : ℂ} {b : ℕ → ℝ} {b' : ℝ}
    (hg : Tendsto g atTop (𝓝 g')) (hm : Tendsto m atTop (𝓝 m')) (hb : Tendsto b atTop (𝓝 b'))
    (hp : 0 < g'.re) (x : Blk) :
    ShiftBound κ α {x} 1 (fun n φ => blockWeight (H n) (g n) (m n) (b n) φ x) := by
  intro r hr φ ψ _
  obtain ⟨M,hM,h⟩ := bounded_weight {x} hg hp hm hb
  refine ⟨M,hM,?_⟩
  filter_upwards [hr.eventually h] with n hn
  refine ⟨?_,fun ζ => (hn (ho (r n)) _).trans (le_mul_of_one_le_right hM
    (one_le_pow₀ (weight_one hk ha {x} ζ)))⟩
  have ht := (potential_smooth (σ := 6) (hσ := by decide) (X := {x}) (ho (r n))
    (by decide) ∅ (g (r n)) (m (r n)) (b (r n))).continuous.neg.cexp
  simp only [blockWeight,map_add]
  exact ht.measurable.comp (measurable_const.add (restrictSmooth_measurable _ _ _))

theorem mesh_factors {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1) (he : ε ∈ Ioc (0:ℝ) (1/5))
    (ho : Odd L) (hl : 1 < (L:ℝ))
    (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F (power ε) ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    {w : WeightedKernels} (hw : RepresentsKernel F (power ε) u w)
    (P : Measure Sm) (hk : 0 < κ) {N g m : ℝ} (hp : 0 < v.g.re) (ht : Tendsto k atTop atTop) :
    let S := actual hs hn ho he κ c
    S.CriticalOrbit N g m → v.InRange (S.late 0) → Approaches atTop (S.run g m) v →
    Factors κ (fluctuationStrength L ε κ) (fun n => layer S g m (k n))
      (continuousLayer L ε (continuumCov F (power ε)) P (v.input w)) := by
  intro S hcrit hbox H
  let s := power ε
  let α := fluctuationStrength L ε κ
  have ha : 0 < α := by
    have hL := zero_lt_one.trans hl
    unfold α fluctuationStrength
    positivity
  have hak := (BMS.Order.fluctuation_strength_bounds ho.pos
    (show ε ∈ Ioc (0:ℝ) 1 from ⟨he.1,by linarith [he.2]⟩) ⟨hk,le_rfl⟩).2
  have hak' : α ≤ 3*κ := by unfold α; linarith
  have hv := approach_comp H ht
  have hN : ∀ i, Odd (L^k i) := fun _ => ho.pow
  have hc := zero_limit F (power_interval he) hl ht
  have hb := (zero_limit F (power_interval he) hl ((tendsto_add_atTop_nat 1).comp ht)).const_mul
    ((L:ℝ)^(-(2*d S)))
  refine ⟨fun X => ?_,fun x => ⟨block_limit hN (mesh_depth hl ht) hv.1 hv.2.1 hc x,
    block_bound hN hk ha hv.1 hv.2.1 hc hp x⟩,fun x => ?_⟩
  · have hlate := ht.eventually hcrit.2.2.2
    have hU : ∀ᶠ i in atTop, (S.run g m (k i)).w = orbitKernel F s L (k i) :=
      hlate.mono fun _ h => h.1.1
    let t := S.late 0
    have hR : ∀ᶠ i in atTop, SupportedOnPolymers L 0 (S.run g m (k i)).R ∧
        ∀ Y, IsPoly L 0 Y → WeakJet.Bounded t.h κ (1/4*t.f) ((S.run g m (k i)).R Y) := by
      filter_upwards [hlate] with i hi
      exact ⟨hi.1.2.1,fun Y hy => ⟨hi.1.2.2.2 Y hy,
        (le_polymerNorm ho.pos le_rfl hy _).trans hi.2.2.2.1⟩⟩
    have hC : 0 ≤ 1/4*t.f := mul_nonneg (by norm_num) (Stage.f_pos (s := t) he.1).le
    refine patch_shift (X := X) (F := fun n => bulk S g m (k n) X)
      (G := stepInputK L 0 (continuumCov F s).C (v.input w) X) ?_
    intro r hr φ ψ hφ
    exact activity_limit hB hF hn hu hz (power_interval he) ho hl hw (ht.comp hr)
      (approach_comp hv hr) hk.le ha hak' hp hC (hr.eventually hU) (hr.eventually hR)
      hbox.2.2.2.2.1.support (hφ X)
  · have hb' : Tendsto (fun i => b S (k i)) atTop
        (𝓝 ((L:ℝ)^(-(2*scalingDimension ε))*(continuumCov F s).Cp 0)) := by
      rw [← Contour.dimension]; exact hb
    exact block_limit hN (mesh_depth hl ht) hv.1 hv.2.1 hb' x

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
