import ConformalQFT.WeakBlock
import ConformalPhi4.BMSInsertionRegion

/-! Reblocking and extraction in the limit at a fixed output support.
No regularity of the limiting activity beyond joint convergence is
needed to pass through a Gaussian integral. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Joint
open scoped ENNReal SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] sites meshPotential BMS.potential Q.weighted localQ

variable {ι : Type} {l : Filter ι} {Z : Finset Blk} {L : ℕ} {κ ε : ℝ}

def labels (ho : Odd L) (d : ℝ) (φ : Patch Z) (A : Moving.Rem)
    (D : ∀ x : Blk, Patch {x} → Patch {x} → ℂ) : Pieces
  | .inl X => fun ζ => if h : ∀ x ∈ X, up (L := L) x ∈ Z then
      A X ((show Patch X from ζ)+shrinkField ho d h φ) else 0
  | .inr x => fun ζ => if h : up (L := L) x ∈ Z then D x ζ (Step.pull ho d φ h) else 0

def meshLabels (ho : Odd L) (d : ℝ) (φ : Patch Z) (N : ℕ) (C : Site → ℝ) (ct : ℝ)
    (U : Moving.State) :=
  labels ho d φ (U.activity N L 0 C) (fun _ => localDifference N U.g U.m (C 0) ct)

def bulkLabels (ho : Odd L) (d : ℝ) (φ : Patch Z) (C : Cov) (v : StepInput 6 (by decide)) :=
  labels ho d φ (stepInputK L 0 C.C v)
    (fun _ => localP v.g v.m (C.C 0) ((L:ℝ)^(-(2*d))*C.Cp 0))

def bulkOmit (ho : Odd L) (d : ℝ) (g m : ℂ) (ct : ℝ) (φ : Patch Z) (x : Blk) :=
  if hx : up (L := L) x ∈ Z then
    Complex.exp (-BMS.potential univ g m ct (Step.pull ho d φ hx)) else 1

lemma factorK_eq (ho : Odd L) (d : ℝ) (φ : Patch Z) (N : ℕ) (C : Site → ℝ) (ct : ℝ)
    (U : Moving.State) :
    Step.factorK N ho d C ct U φ 1 = fromK (meshLabels ho d φ N C ct U) := by
  funext X ζ
  simp only [Step.factorK,double_one,fromK,meshLabels,labels,restrict]

lemma factorP_eq (ho : Odd L) (d : ℝ) (φ : Patch Z) (N : ℕ) (C : Site → ℝ) (ct : ℝ)
    (U : Moving.State) :
    Step.factorP N ho d U.g U.m (C 0) ct φ 1 = fromP (meshLabels ho d φ N C ct U) := by
  funext x ζ
  simp only [Step.factorP,single_one,fromP,meshLabels,labels,restrict]

lemma omit_limit (ho : Odd L) (d : ℝ) {N : ι → ℕ}
    (hN : ∀ i, Odd (N i)) (ht : Tendsto N l atTop)
    {g m : ι → ℂ} {g' m' : ℂ} {c : ι → ℝ} {c' : ℝ}
    (hg : Tendsto g l (𝓝 g')) (hm : Tendsto m l (𝓝 m')) (hc : Tendsto c l (𝓝 c'))
    {φ : ι → Patch Z} {ψ : Patch Z} (hφ : Tendsto φ l (𝓝 ψ)) (x : Blk) :
    Tendsto (fun i => Step.omitted (N i) ho d (g i) (m i) (c i) (φ i) x) l
      (𝓝 (bulkOmit ho d g' m' c' ψ x)) := by
  simp only [Step.omitted,bulkOmit,Step.pull]
  split
  · exact (potential_limit hN ht ((continuous_shrinkField ho _ d).continuousAt.tendsto.comp hφ)
      hg hm hc).neg.cexp
  · exact tendsto_const_nhds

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
    {P : Measure Sm} [IsProbabilityMeasure P]
    (hP : Shell.Gaussian (Shell.limitKernel F (power ε) (Ioc 1 L)) P)
    {k : ι → ℕ} (ht : Tendsto k l atTop)
    {U : ι → Moving.State} {v : Moving.Bulk} (hv : Moving.Approaches l U v)
    (hp : 0 < v.g.re)
    (hU : ∀ᶠ i in l, (U i).w = orbitKernel F (power ε) L (k i))
    {h C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ᶠ i in l, SupportedOnPolymers L 0 (U i).R ∧
      ∀ X, IsPoly L 0 X → WeakJet.Bounded h κ C ((U i).R X))
    (hv' : SupportedOnPolymers L 0 v.R)
    {φ : ι → Patch Z} {ψ : Patch Z} (hφ : Tendsto φ l (𝓝 ψ))

include hB hF hn hu hz he ho hl hw ht hv hp hU hC hR hv' hφ in
theorem label_limit (hk : 0 < κ) (a : Label) :
    let s := power ε
    let d := (3-2*s)/2
    let c := Shell.covariance F s d L
    PatchLimit l κ (fluctuationStrength L ε κ)
      (fun i => meshLabels ho d (φ i) (L^(k i)) (c (k i))
        ((L:ℝ)^(-(2*d))*c (k i+1) 0) (U i) a)
      (bulkLabels ho d ψ (continuumCov F s) (v.input w) a) := by
  intro s d c
  have ha : 0 < fluctuationStrength L ε κ := by
    have hL := zero_lt_one.trans hl
    unfold fluctuationStrength
    positivity
  have hak := (BMS.Order.fluctuation_strength_bounds ho.pos
    (show ε ∈ Ioc (0:ℝ) 1 from ⟨he.1,by linarith [he.2]⟩) ⟨hk,le_rfl⟩).2
  cases a with
  | inl X =>
    by_cases hy : ∀ x ∈ X, up (L := L) x ∈ Z
    · have hy' := (continuous_shrinkField ho hy d).continuousAt.tendsto.comp hφ
      simp only [meshLabels,bulkLabels,labels,dif_pos hy]
      exact activity_limit hB hF hn hu hz (power_interval he) ho hl hw ht hv hk.le ha
        (by linarith) hp hC hU hR hv' hy'
    · simp only [meshLabels,bulkLabels,labels,dif_neg hy]
      exact patch_zero ..
  | inr x =>
    by_cases hy : up (L := L) x ∈ Z
    · have hy' : Tendsto (fun i => Step.pull ho d (φ i) hy) l (𝓝 (Step.pull ho d ψ hy)) :=
        (continuous_shrinkField ho _ d).continuousAt.tendsto.comp hφ
      have hc := (zero_limit F (power_interval he) hl ((tendsto_add_atTop_nat 1).comp ht)).const_mul
        ((L:ℝ)^(-(2*d)))
      simp only [meshLabels,bulkLabels,labels,dif_pos hy]
      exact single_limit (fun _ => ho.pow) (mesh_depth hl ht) hk.le ha.le hv.1 hp hv.2.1
        (zero_limit F (power_interval he) hl ht) hc hy'
    · simp only [meshLabels,bulkLabels,labels,dif_neg hy]
      exact patch_zero ..

include hu hz he ho hl hw hP ht hv hp hU hC hR hv' hφ in
theorem path_limit [l.NeBot] (hk : κ ∈ Ioc 0 (patch_cost hs hr hB hF hn).choose)
    (ha : ∀ X, IsPoly L 0 X → ∀ j, Tendsto (fun i =>
      probes (U i) (noise hs hn (power_interval he) hl.le (k i)) (Contour.ct F ε L (k i)) X j)
      l (𝓝 (continuumProbe F (power ε) L P v X j))) :
    let s := power ε
    let d := (3-2*s)/2
    Tendsto (fun i => Step.path F s ho (k i)
      (noise hs hn (power_interval he) hl.le (k i)) (U i) 1 Z (φ i)) l
      (𝓝 (concreteK L ho d (continuumCov F s) P id (v.input w) Z ψ)) := by
  intro s d
  have hs' := power_interval he
  let D := continuumCov F s
  let c := Shell.covariance F s d L
  let μ (i) := noise hs hn hs' hl.le (k i)
  let b (i) := (L:ℝ)^(-(2*d))*c (k i+1) 0
  let a (i) := probes (U i) (μ i) (b i)
  have ha' : ∀ X, IsPoly L 0 X → ∀ j, Tendsto (fun i => a i X j)
      l (𝓝 (continuumProbe F s L P v X j)) := by
    simpa only [a,μ,b,c,s,d,Contour.ct,Contour.cov,Contour.dimension] using ha
  by_cases hZ : IsPoly L 1 Z
  swap
  · simp only [Step.path,concreteK,if_neg hZ]; exact tendsto_const_nhds
  let gL : ι → ℂ := fun i => scalePower L d 4 * (U i).g
  have hg : Tendsto gL l (𝓝 (scalePower L d 4*v.g)) := hv.1.const_mul _
  have hc : Tendsto b l (𝓝 ((L:ℝ)^(-(2*d))*D.Cp 0)) :=
    (zero_limit F hs' hl ((tendsto_add_atTop_nat 1).comp ht)).const_mul _
  have h₁ := omit_limit ho d (fun _ => ho.pow) (mesh_depth hl ht) hv.1 hv.2.1 hc hφ
  have h₂ := label_limit hB hF hn hu hz he ho hl hw ht hv hp hU hC hR hv' hφ hk.1
  have h₃ := fluct_limit hs hr hB hF hn he hl hP hk ho ht h₂ h₁
    (kids_level ho (i := 0) (nb_lev hZ.2))
  have h₄ (W) (hW : W ∈ SmA L (nb Z)) := counter_limit hn hs' ho hl ht hg ha' hZ hφ hW
  have h₅ := vacuum_limit hn hs' ho hl ht hg ha'
  have h₆ := finite_limit L (nb Z) Z h₁ h₃ h₄ (fun x _ => h₅ x)
  simp only [Step.path,if_pos hZ,factorK_eq,factorP_eq,concreteK,id_eq]
  simpa only [gL,a,b,c,μ,D,scalePower,Nat.cast_ofNat,continuumProbe,Moving.Bulk.input,
    bulkOmit,bulkLabels,fromK,fromP,labels,Step.pull,restrict] using! h₆

end
end ConformalQFT.Lattice.Mesh
