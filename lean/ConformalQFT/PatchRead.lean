import ConformalQFT.PatchAverage
import ConformalQFT.WeakOrbit

/-! Convergence at the extraction directions. The derivatives of the
averages are evaluated against the patch law at a fixed field, while
the input derivatives converge on varying fields. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.StepReg
open scoped ENNReal SchwartzMap FourierTransform Real
open private BMS.Order.translate_dominated from ConformalPhi4.BMS.TaylorAverage
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ι : Type} {l : Filter ι} [l.NeBot] {X : Finset Blk}
    {L j : ℕ} {κ ε h C : ℝ} {P : Measure Sm} [IsProbabilityMeasure P]
local notation "V" => Patch X

private lemma read_mean {R : V → ℂ} (hh : 0 < h) (hk : 0 ≤ κ)
    (hf : Reg 9 R) (hb : fieldNorm h κ R ≠ ⊤)
    (hi : Integrable (fun ζ => ‖largeReg κ ζ‖^2) (patchLaw X P : Measure V)) :
    ContDiff ℝ 9 (averagedR P (restrict X) R) ∧
    ∀ j ≤ 9, ∀ v : Fin j → V,
      iteratedFDeriv ℝ j (averagedR P (restrict X) R) 0 v =
        ∫ ζ, iteratedFDeriv ℝ j R (restrict X ζ) v ∂P := by
  obtain ⟨A,rfl⟩ := hf
  have hi' : Integrable (fun ζ => largeReg (2*κ) (restrict X ζ)) P := by
    simp only [large_square] at hi
    exact (patch_integrable (large_continuous _)).mp hi
  have J := BMS.Order.translate_dominated A (trace_bound_uniform (by decide)) hh hk hb hi'
  have H : BMS.Order.Fluct.WeakJets P 9 (fun ζ ψ => A (restrict X ζ + ψ)) :=
    ⟨J.smooth,fun x => (read_meas (show Reg 9 A from ⟨A,rfl⟩) x).aestronglyMeasurable,J.bound⟩
  refine ⟨H.contDiff,fun j hj v => ?_⟩
  simpa only [iteratedFDeriv_comp_add_left,add_zero] using! H.interchange hj 0 v

private lemma test_cont {R : V → ℂ} (hR : ContDiff ℝ (9:ℕ) R) (hj : j ≤ 9) (v : Fin j → V) :
    Continuous (fun x => iteratedFDeriv ℝ j R x v) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℂ v).continuous.comp
    ((contDiff_nat_iff_continuous_differentiable.mp hR).1 j hj)

private lemma test_bound (hh : 0 < h) (hc : 0 ≤ C) (κ : ℝ) (hj : j ≤ 9) (v : Fin j → V) :
    ∃ M : ℝ, ∀ R : V → ℂ, WeakJet.Bounded h κ C R →
      ∀ x, ‖iteratedFDeriv ℝ j R x v‖ ≤ M * largeReg κ x := by
  obtain ⟨D,hD,hq⟩ := trace_bound_uniform (X := X) (hσ := (by decide : 2 ≤ 6)) (by decide)
  let a := (h^j / (j.factorial:ℝ))⁻¹
  refine ⟨(D+1)^j*(a*C)*(∏ i, ‖v i‖),?_⟩
  rintro R ⟨⟨A,rfl⟩,hb⟩ x
  have hs := UV.Coupling.sharp_ten A hh hc hb x (show j ≤ 10 by omega)
  have ho := opNorm_of_sharp (by positivity : 0 < D+1)
    (fun x => (hq x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (by unfold largeReg; positivity) hs
  refine ((iteratedFDeriv ℝ j A.toFun x).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right ho (by positivity)).trans_eq ?_)
  unfold a
  ring

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : ε ∈ Ioc (0:ℝ) (1/5)) (hl : 1 < (L:ℝ))
    (hP : Shell.Gaussian (Shell.limitKernel F (power ε) (Ioc 1 L)) P)

include hr hB hF hP in
theorem mean_limit {k : ι → ℕ} (ht : Tendsto k l atTop) (hh : 0 < h) (hk : 0 < κ)
    (hC : 0 ≤ C) {R : ι → V → ℂ} {r : V → ℂ}
    (hb : ∀ᶠ i in l, WeakJet.Bounded h κ C (R i)) (hv : WeakJet.Vary l R r)
    (hreg : Reg 9 r) (hfin : fieldNorm h κ r ≠ ⊤)
    (hi : ∀ j, let Q := (patchLaw X (noise hs hn (power_interval he) hl.le j) : Measure V)
      Integrable (fun x => ‖largeReg κ x‖^2) Q ∧ (∫ x, ‖largeReg κ x‖^2 ∂Q) ≤ 2^X.card) :
    let μ := noise hs hn (power_interval he) hl.le
    let A := fun i => averagedR (μ (k i)) (restrict X) (R i)
    let a := averagedR P (restrict X) r
    ContDiff ℝ 9 a ∧ (∀ᶠ i in l, ContDiff ℝ 9 (A i)) ∧
    ∀ j ≤ 9, ∀ v : Fin j → V, Tendsto (fun i => iteratedFDeriv ℝ j (A i) 0 v) l
      (𝓝 (iteratedFDeriv ℝ j a 0 v)) := by
  intro μ A a
  have hmono {R : V → ℂ} (hR : WeakJet.Bounded h κ C R) :
      Reg 9 R ∧ fieldNorm h κ R ≠ ⊤ := by
    obtain ⟨⟨T,rfl⟩,hT⟩ := hR
    refine ⟨⟨⟨_,T.smooth.of_le (by norm_num),fun j hj => T.finiteSharp j (by omega),
      fun j hj => T.continuousSharp j (by omega)⟩,rfl⟩,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_ hT)⟩
    unfold fieldNorm BMS.Order.fieldNorm
    exact iSup_mono fun y => ENNReal.div_le_div_right (Finset.sum_le_sum_of_subset
      (Finset.range_mono (by decide : 10 ≤ 10+1))) _
  have hi' := WeakAverage.square (F := fun _ x => largeReg κ x)
    (patch_tight hs hr hB hF hn (power_interval he) hl.le X)
    (patch_identify hs hr hB hF hn (power_interval he) hl hP X) (large_continuous κ)
    (fun x => ((large_continuous κ).tendsto x).comp tendsto_snd)
    (Eventually.of_forall fun j => ⟨(large_continuous κ).measurable,hi j⟩)
  obtain ⟨ha,hread⟩ := read_mean hh hk.le hreg hfin hi'.1
  have H (i) (hR : WeakJet.Bounded h κ C (R i)) :=
    read_mean hh hk.le (hmono hR).1 (hmono hR).2 (hi (k i)).1
  refine ⟨ha,hb.mono fun i hi => (H i hi).1,fun j hj v => ?_⟩
  obtain ⟨M,hM⟩ := test_bound hh hC κ hj v
  have hm : WeakAverage.Varies l (fun i x => iteratedFDeriv ℝ j (R i) x v)
      (fun x => iteratedFDeriv ℝ j r x v) := by
    intro x
    exact hv.test tendsto_fst hj tendsto_snd tendsto_const_nhds
  have htest := dominated_average hs hr hB hF hn he hl hP ht (test_cont hreg.smooth hj v)
    hm (hb.mono fun i hi => ⟨test_cont (hmono hi).1.smooth hj v,hM _ hi⟩) hi
  unfold a
  rw [hread j hj v]
  exact htest.congr' (hb.mono fun i hR => ((H i hR).2 j hj v).symm)

omit [l.NeBot] in
private lemma coeff_limit {g m r₀ r₂ r₄ : ι → ℂ} {b : ι → ℝ} {a : ι → Fin 3 → ℂ}
    {g' m' r₀' r₂' r₄' : ℂ} {b' : ℝ} {a' : Fin 3 → ℂ}
    (hg : Tendsto g l (𝓝 g')) (hm : Tendsto m l (𝓝 m')) (hb : Tendsto b l (𝓝 b'))
    (h₀ : Tendsto r₀ l (𝓝 r₀')) (h₂ : Tendsto r₂ l (𝓝 r₂')) (h₄ : Tendsto r₄ l (𝓝 r₄'))
    (ha : ∀ j, Tendsto (fun i => a i j) l (𝓝 (a' j))) (n : ℕ) (j : Fin 6) :
    Tendsto (fun i => remainderCoefficients n (g i) (m i) (b i) (r₀ i) (r₂ i) (r₄ i) (a i) j) l
      (𝓝 (remainderCoefficients n g' m' b' r₀' r₂' r₄' a' j)) := by
  have hbc : Tendsto (fun i => (b i : ℂ)) l (𝓝 (b':ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hb
  have hV := (((hg.const_mul 3).mul (hbc.pow 2)).sub (hm.mul hbc)).const_mul (n:ℂ)
  have hpf := ((Complex.continuous_exp.tendsto _).comp hV).div_const (n:ℂ)
  have hV₂ := (hm.sub ((hg.const_mul 6).mul hbc)).const_mul (2*(n:ℂ))
  have hV₄ := hg.const_mul (24*(n:ℂ))
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hpf.div_const 24).mul (((h₄.add ((h₂.const_mul 6).mul hV₂)).add
      (h₀.mul hV₄)).add ((h₀.const_mul 3).mul (hV₂.pow 2)))
  · exact (hpf.div_const 2).mul (h₂.add (h₀.mul hV₂))
  · exact hpf.mul (ha 0)
  · exact hpf.mul (ha 1)
  · exact hpf.mul (ha 2)
  · exact hpf.mul h₀

include hr hB hF hP in
theorem read_limit {k : ι → ℕ} (ht : Tendsto k l atTop) (hh : 0 < h) (hk : 0 < κ)
    (hC : 0 ≤ C) {R : ι → V → ℂ} {r : V → ℂ}
    (hb : ∀ᶠ i in l, WeakJet.Bounded h κ C (R i)) (hv : WeakJet.Vary l R r)
    (hreg : Reg 9 r) (hfin : fieldNorm h κ r ≠ ⊤)
    (hi : ∀ j, let Q := (patchLaw X (noise hs hn (power_interval he) hl.le j) : Measure V)
      Integrable (fun x => ‖largeReg κ x‖^2) Q ∧ (∫ x, ‖largeReg κ x‖^2 ∂Q) ≤ 2^X.card)
    {g m : ι → ℂ} {b : ι → ℝ} {g' m' : ℂ} {b' : ℝ}
    (hg : Tendsto g l (𝓝 g')) (hm : Tendsto m l (𝓝 m')) (hc : Tendsto b l (𝓝 b'))
    (j : Fin 6) :
    Tendsto (fun i => extractR (noise hs hn (power_interval he) hl.le (k i))
      (restrict X) (R i) (g i) (m i) (b i) j) l (𝓝 (extractR P (restrict X) r g' m' b' j)) := by
  obtain ⟨ha,hA,hjet⟩ := mean_limit hs hr hB hF hn he hl hP ht hh hk hC hb hv hreg hfin hi
  let μ := noise hs hn (power_interval he) hl.le
  let A := fun i => averagedR (μ (k i)) (restrict X) (R i)
  let a := averagedR P (restrict X) r
  let J (f : V → ℂ) (n : ℕ) (v : V) := iteratedDeriv n (fun t : ℝ => f (t • v)) 0
  have H (n : ℕ) (hn : n ≤ 9) (v : V) :
      Tendsto (fun i => J (A i) n v) l (𝓝 (J a n v)) := by
    unfold J
    rw [← Projection.diag_line ha hn]
    exact (hjet n hn (fun _ => v)).congr' (hA.mono fun _ h => Projection.diag_line h hn v)
  let o := restrict X (cst 1)
  let y := fun i => restrict X (crdF i (bar X i))
  let mix (f : V → ℂ) (i) := (J f 2 (o+y i) - J f 2 o - J f 2 (y i))/2
  have h₂ := H 2 (by decide)
  exact coeff_limit (a := fun i => mix (A i)) (a' := mix a) hg hm hc (H 0 (by decide) o)
    (h₂ o) (H 4 (by decide) o) (fun i =>
      (((h₂ (o+y i)).sub (h₂ o)).sub (h₂ (y i))).div_const 2) X.card j

end
end ConformalQFT.Lattice.Mesh
