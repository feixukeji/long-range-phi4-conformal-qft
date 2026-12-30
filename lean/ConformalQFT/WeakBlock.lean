import ConformalQFT.WeakFactors
import ConformalPhi4.BMS.LocalParameters

/-! Limits on one occupied polymer and one occupied singleton. -/
namespace ConformalQFT.Lattice
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open scoped ENNReal SchwartzMap FourierTransform Real
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option Elab.async false

def Moving.Bulk.input (v : Moving.Bulk) (w : WeightedKernels) : StepInput 6 (by decide) :=
  ⟨v.g,v.m,w,v.R⟩

namespace Mesh

attribute [local irreducible] sites meshPotential BMS.potential

variable {ι : Type} {l : Filter ι} {X : Finset Blk} {L : ℕ} {κ α : ℝ}

lemma single_limit {a : Blk} {N : ι → ℕ} (ho : ∀ i, Odd (N i)) (hN : Tendsto N l atTop)
    (hk : 0 ≤ κ) (ha : 0 ≤ α)
    {g m : ι → ℂ} {g' m' : ℂ} {b c : ι → ℝ} {b' c' : ℝ}
    (hg : Tendsto g l (𝓝 g')) (hp : 0 < g'.re) (hm : Tendsto m l (𝓝 m'))
    (hb : Tendsto b l (𝓝 b')) (hc : Tendsto c l (𝓝 c'))
    {φ : ι → Patch {a}} {ψ : Patch {a}} (hφ : Tendsto φ l (𝓝 ψ)) :
    PatchLimit l κ α (fun i ζ => localDifference (N i) (g i) (m i) (b i) (c i) ζ (φ i))
      (fun ζ => localP g' m' b' c' ζ ψ) := by
  constructor
  · intro ζ
    have ht : Tendsto Prod.fst (l ×ˢ 𝓝 ζ) l := tendsto_fst
    have hv := (tendsto_snd (f := l) (g := 𝓝 ζ)).add (hφ.comp ht)
    have h₁ := potential_limit (H := N ∘ Prod.fst) (fun i => ho i.1) (hN.comp ht) hv
      (hg.comp ht) (hm.comp ht) (hb.comp ht)
    have h₂ := (potential_limit ho hN hφ hg hm hc).comp ht
    simpa only [Function.comp_def,localDifference,localP] using! h₁.neg.cexp.sub h₂.neg.cexp
  obtain ⟨D,hD,hd⟩ := bounded_weight {a} hg hp hm hb
  obtain ⟨M,hM,hu⟩ := bounded_weight {a} hg hp hm hc
  refine ⟨D+M,by positivity,?_⟩
  filter_upwards [hd,hu] with i hi hi'
  have H := (potential_smooth (hσ := by decide) (σ := 6) (X := {a})
    (ho i) (by decide) ∅ (g i) (m i) (b i)).continuous
  refine ⟨(H.comp (continuous_id.add continuous_const)).neg.cexp.sub continuous_const,fun ζ => ?_⟩
  exact (norm_sub_le ..).trans ((add_le_add (hi (ho i) _) (hi' (ho i) _)).trans
    (le_mul_of_one_le_right (by positivity) (fluct_one (by positivity) ha ζ)))

variable {F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)} {u : 𝓢(R3,ℝ)}
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {s : ℝ} (hu : ∀ p : R3, 𝓕 (toC u) ((2*π)⁻¹ • p) = (Shell.profile F s ‖p‖ : ℂ))
    (hz : ∀ x, 1/128 ≤ ‖x‖ → u x = 0)
    (he : s ∈ Ioc (3/4:ℝ) (4/5)) (ho : Odd L) (hl : 1 < (L:ℝ))
    {w : WeightedKernels} (hw : RepresentsKernel F s u w)
    {k : ι → ℕ} (ht : Tendsto k l atTop)
    {U : ι → Moving.State} {v : Moving.Bulk} (hv : Moving.Approaches l U v)

include hB hF hn hu hz he ho hl hw ht in
theorem weighted_q_limit {j : ℕ} (hx : IsPoly L j X)
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ))
    {g m : ι → ℂ} {g' m' : ℂ} (hg : Tendsto g l (𝓝 g')) (hm : Tendsto m l (𝓝 m')) :
    let C := continuumCov F s
    Tendsto (fun i => Q.weighted (L^(k i)) L j (g i) (m i)
      (Shell.covariance F s ((3-2*s)/2) L (k i)) (orbitKernel F s L (k i)) (φ i)) l
      (𝓝 (localQ L j g' C.C w ψ * Complex.exp (-BMS.potential univ g' m' (C.C 0) ψ))) := by
  intro C
  exact (q_limit hB hF hn hu hz he ho hl hw hx ht hφ hg).mul
    (potential_limit (fun _ => ho.pow) (mesh_depth hl ht) hφ hg hm (zero_limit F he hl ht)).neg.cexp

include hB hF hn hu hz he ho hl hw ht hv in
theorem activity_varies (hx : IsPoly L 0 X)
    (hU : ∀ᶠ i in l, (U i).w = orbitKernel F s L (k i))
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ)) :
    WeakAverage.Varies l
      (fun i ζ => (U i).activity (L^(k i)) L 0 (Shell.covariance F s ((3-2*s)/2) L (k i)) X
        (ζ+φ i)) (fun ζ => stepInputK L 0 (continuumCov F s).C (v.input w) X (ζ+ψ)) := by
  intro ζ
  have ht' : Tendsto Prod.fst (l ×ˢ 𝓝 ζ) l := tendsto_fst
  have hφ' := (tendsto_snd (f := l) (g := 𝓝 ζ)).add (hφ.comp ht')
  have hq := weighted_q_limit hB hF hn hu hz he ho hl hw (ht.comp ht') hx hφ'
    (hv.1.comp ht') (hv.2.1.comp ht')
  refine (hq.add ((hv.2.2 X).value ht' hφ')).congr' ?_
  filter_upwards [ht'.eventually hU] with i hi
  simp only [Input.activity,Function.comp_apply,hi]

include hB hF hn he ho hl ht hv in
lemma activity_dominated (hx : IsPoly L 0 X)
    (hk : 0 ≤ κ) (ha : 0 < α) (hak : α ≤ 3*κ) (hp : 0 < v.g.re)
    {h C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ᶠ i in l, (U i).w = orbitKernel F s L (k i))
    (hR : ∀ᶠ i in l, WeakJet.Bounded h κ C ((U i).R X))
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ)) :
    let f := fun i ζ => (U i).activity (L^(k i)) L 0 (Shell.covariance F s ((3-2*s)/2) L (k i)) X
      (ζ+φ i)
    ∃ M ≥ (0:ℝ), ∀ᶠ i in l, Continuous (f i) ∧ ∀ ζ, ‖f i ζ‖ ≤ M * fluctReg (3*κ) α ζ := by
  obtain ⟨A,_,H⟩ := uniform_control hB hF hn
  have hr (i) := H s he L ho.pos (k i)
  have hA : A ≤ max A 1 := le_max_left ..
  have hc (i) : CovBound (L^(k i)) (max A 1) (Shell.covariance F s ((3-2*s)/2) L (k i)) :=
    fun z => ⟨((hr i).2.2.1 z).1.trans hA,
      ((hr i).2.2.1 z).2.trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _))⟩
  obtain ⟨M,hQ,hq⟩ := shifted_q hx ho.pos hak ha (le_max_right ..)
    (fun i => ho.pow) (fun i => Contour.kernel_mono (hr i).2.1 hA) hc hφ hv.1
  obtain ⟨D,hD,hd⟩ := shifted_r hk ha.le hC hR hφ
  obtain ⟨E,hE,hb⟩ := bounded_weight X hv.1 hp hv.2.1 (zero_limit F he hl ht)
  refine ⟨M*E+D,by positivity,?_⟩
  filter_upwards [hU,hq,hd,hb] with i hi hiq hid hib
  simp only [Input.activity,Q.weighted,hi]
  have hV := (potential_smooth (σ := 6) (hσ := by decide) (X := X)
    (H := L^(k i)) ho.pow (by decide) ∅ (U i).g (U i).m
    (Shell.covariance F s ((3-2*s)/2) L (k i) 0)).continuous
  have ht' : Continuous (fun ζ => ζ+φ i) := continuous_id.add continuous_const
  refine ⟨((hiq.1.mul hV.neg.cexp).add hid.1).comp ht',fun ζ => ?_⟩
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,add_mul,mul_right_comm M]
  exact add_le_add (mul_le_mul (hiq.2 ζ) (hib ho.pow _) (norm_nonneg _)
    ((norm_nonneg _).trans (hiq.2 ζ))) (hid.2 ζ)

include hB hF hn hu hz he ho hl hw ht hv in
theorem activity_limit (hk : 0 ≤ κ) (ha : 0 < α) (hak : α ≤ 3*κ) (hp : 0 < v.g.re)
    {h C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ᶠ i in l, (U i).w = orbitKernel F s L (k i))
    (hR : ∀ᶠ i in l, SupportedOnPolymers L 0 (U i).R ∧
      ∀ X, IsPoly L 0 X → WeakJet.Bounded h κ C ((U i).R X))
    (hv' : SupportedOnPolymers L 0 v.R)
    {φ : ι → Patch X} {ψ : Patch X} (hφ : Tendsto φ l (𝓝 ψ)) :
    PatchLimit l κ α
      (fun i ζ => (U i).activity (L^(k i)) L 0 (Shell.covariance F s ((3-2*s)/2) L (k i)) X
        (ζ+φ i)) (fun ζ => stepInputK L 0 (continuumCov F s).C (v.input w) X (ζ+ψ)) := by
  by_cases hx : IsPoly L 0 X
  · exact ⟨activity_varies hB hF hn hu hz he ho hl hw ht hv hx hU hφ,
      activity_dominated hB hF hn he ho hl ht hv hx hk ha hak hp hC hU
        (hR.mono fun _ h => h.2 X hx) hφ⟩
  have hh : ∀ᶠ i in l, ∀ ζ : Patch X,
      (U i).activity (L^(k i)) L 0 (Shell.covariance F s ((3-2*s)/2) L (k i)) X ζ = 0 := by
    filter_upwards [hR] with i hi ζ
    simp only [Input.activity,Q.weighted,meshQ,if_neg hx,zero_mul,hi.1 X hx,add_zero]
  refine ⟨fun ζ => ?_,0,le_rfl,?_⟩
  · have hh' := stepInputK_supported (u := v.input w) (continuumCov F s).C hv' X hx
    simp only [hh']
    exact tendsto_const_nhds.congr' ((tendsto_fst (f := l) (g := 𝓝 ζ)).eventually hh |>.mono
      fun _ hi => (hi _).symm)
  filter_upwards [hh] with i hi
  simp only [hi,norm_zero,zero_mul]
  exact ⟨continuous_const,fun _ => le_rfl⟩

end Mesh
end
end ConformalQFT.Lattice
