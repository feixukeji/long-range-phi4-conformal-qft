import ConformalQFT.MeshLocalLimit

/-! Passage through the finite extraction formula. Only the coefficients
of small polymers at the output level occur in the products. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Finset
open Polymer Reblock Extraction
open scoped ENNReal SchwartzMap Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ι : Type} {l : Filter ι} {Z : Finset Blk} {L : ℕ}

lemma extr_limit (L : ℕ) (Λ Z : Finset Blk) (S : Finset (Finset Blk))
    {v : ι → Blk → ℂ} {v' : Blk → ℂ}
    {K : ι → Finset Blk → ℂ} {K' : Finset Blk → ℂ}
    {F : ι → Finset Blk → Blk → ℂ} {F' : Finset Blk → Blk → ℂ}
    (hv : ∀ x, Tendsto (fun i => v i x) l (𝓝 (v' x)))
    (hk : ∀ X, Tendsto (fun i => K i X) l (𝓝 (K' X)))
    (hf : ∀ X ∈ S, ∀ x, Tendsto (fun i => F i X x) l (𝓝 (F' X x))) :
    Tendsto (fun i => extr (Tch L) Λ (v i) (K i) (fun X x => Complex.exp (F i X x))
      (fun X x => Complex.exp (-F i X x)) S Z) l
      (𝓝 (extr (Tch L) Λ v' K' (fun X x => Complex.exp (F' X x))
        (fun X x => Complex.exp (-F' X x)) S Z)) := by
  let A := fun i X x => Complex.exp (F i X x)
  let A' := fun X x => Complex.exp (F' X x)
  have hn (x) : Tendsto (fun i => newW (v i) (A i) S x) l (𝓝 (newW v' A' S x)) :=
    (hv x).mul (tendsto_finsetProd _ fun W hw => (hf W (mem_filter.mp hw).1 x).cexp)
  have hp (X) : Tendsto (fun i => Jp (Tch L) (A i) S X) l (𝓝 (Jp (Tch L) A' S X)) := by
    unfold Jp Extraction.act
    refine tendsto_finsetSum _ fun t ht => tendsto_finsetProd _ fun Y hy => ?_
    have hY := mem_powerset.mp (mem_filter.mp (mem_filter.mp ht).1).1 hy
    exact (tendsto_finsetProd _ fun x _ => (hf Y hY x).cexp).sub_const 1
  have hu (X) : Tendsto (fun i => Kt (Tch L) (v i) (K i) (A i) S X) l
      (𝓝 (Kt (Tch L) v' K' A' S X)) :=
    (hk X).sub ((tendsto_finsetProd _ fun x _ => hv x).mul (hp X))
  unfold extr Extraction.act
  refine tendsto_finsetSum _ fun t ht => ?_
  unfold Extraction.term
  split
  · refine ((tendsto_finsetProd _ fun x _ => hn x).mul
      (tendsto_finsetProd _ fun X _ => hu X)).mul (tendsto_finsetProd _ fun W hw => ?_)
    have hW := mem_powerset.mp (mem_filter.mp (mem_filter.mp ht).1).1 (mem_toRight.mp hw)
    exact (tendsto_finsetProd _ fun x _ => (hf W (by simpa using hW) x).neg.cexp).sub_const 1
  · exact tendsto_const_nhds

lemma finite_limit (L : ℕ) (A Z : Finset Blk) {P : ι → Measure Sm} {P' : Measure Sm}
    {v : ι → Blk → ℂ} {v' : Blk → ℂ}
    {K : ι → Finset Blk → Sm → ℂ} {K' : Finset Blk → Sm → ℂ}
    {p : ι → Blk → Sm → ℂ} {p' : Blk → Sm → ℂ}
    {F : ι → Finset Blk → Blk → ℂ} {F' : Finset Blk → Blk → ℂ}
    {e : ι → Blk → ℂ} {e' : Blk → ℂ}
    (hv : ∀ x, Tendsto (fun i => v i x) l (𝓝 (v' x)))
    (hk : ∀ X, Tendsto (fun i => fluctStep L (P i) (kids L A) (v i) (K i) (p i) X) l
      (𝓝 (fluctStep L P' (kids L A) v' K' p' X)))
    (hf : ∀ X ∈ SmA L A, ∀ x, Tendsto (fun i => F i X x) l (𝓝 (F' X x)))
    (he : ∀ x ∈ Z, Tendsto (fun i => e i x) l (𝓝 (e' x))) :
    Tendsto (fun i => finiteStep L (P i) A (v i) (K i) (p i) (F i) (e i) Z) l
      (𝓝 (finiteStep L P' A v' K' p' F' e' Z)) := by
  unfold finiteStep
  simp only [← Complex.exp_sum,← Complex.exp_neg]
  refine (tendsto_finsetSum _ he).neg.cexp.mul (extr_limit L _ _ _ ?_ hk hf)
  exact fun x => tendsto_finsetProd _ fun y _ => hv y

variable {F : 𝓢(ℝ,ℝ)} {s : ℝ}
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : s ∈ Set.Ioc (3/4:ℝ) (4/5)) (ho : Odd L) (hl : 1 < (L:ℝ))
    {k : ι → ℕ} (ht : Tendsto k l atTop)
    {g : ι → ℂ} {g' : ℂ} (hg : Tendsto g l (𝓝 g'))
    {b : ι → Coefficients} {b' : Coefficients}
    (hb : ∀ X, IsPoly L 0 X → ∀ j, Tendsto (fun i => b i X j) l (𝓝 (b' X j)))

lemma mesh_depth (hl : 1 < (L:ℝ)) (ht : Tendsto k l atTop) :
    Tendsto (fun i => L^(k i)) l atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show 1 < L by exact_mod_cast hl)).comp ht

include hn he ho hl ht hg hb in
theorem vacuum_limit (x : Blk) :
    let d := (3-2*s)/2
    Tendsto (fun i => Step.vacuum (L^(k i)) L d (Shell.covariance F s d L (k i+1) 0)
      (added F s L (k i)) (g i) (b i) 1 x) l
      (𝓝 (∑ W ∈ sm L x, extractF₀ L d (continuumCov F s) g' W x b')) := by
  intro d
  have hc := (zero_limit F he hl ((tendsto_add_atTop_nat 1).comp ht)).const_mul ((L:ℝ)^(-(2*d)))
  have hc' := Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  simp only [Step.vacuum,one_pow,one_mul,extractF₀,rVacuum]
  refine tendsto_finsetSum _ fun W hw => ?_
  obtain ⟨hp,h8,_⟩ := (mem_sm_iff ho.pos).mp hw
  refine (qVacuum_limit hn he ho hl h8 hp.2 ht hg).add
    (tendsto_finsetSum _ fun X hX => tendsto_finsetSum _ fun _ _ => ?_)
  have h := hb X (mem_filter.mp hX).2.1
  exact ((h 5).add (hc'.mul (h 1))).add (((hc'.pow 2).const_mul 3).mul (h 0))

include hn he ho hl ht hg hb in
theorem counter_limit (hz : IsPoly L 1 Z) {φ : ι → Patch Z} {ψ : Patch Z}
    (hφ : Tendsto φ l (𝓝 ψ)) {W : Finset Blk} (hw : W ∈ SmA L (nb Z)) (x : Blk) :
    let d := (3-2*s)/2
    let C := continuumCov F s
    Tendsto (fun i => Step.counter (L^(k i)) L d (Shell.covariance F s d L (k i+1) 0)
      (added F s L (k i)) (g i) (b i) (φ i) 1 W x) l
      (𝓝 (if hx : x ∈ Z then extractF₀ L d C g' W x b' +
        extractF₁ L d C g' W b' (restrictField (singleton_subset_iff.mpr hx) ψ) else 0)) := by
  intro d C
  simp only [Step.counter,one_pow,one_mul]
  by_cases hx : x ∈ Z
  swap
  · simp only [dif_neg hx]; exact tendsto_const_nhds
  have h := (continuous_restrictField (singleton_subset_iff.mpr hx)).continuousAt.tendsto.comp hφ
  obtain ⟨hsub,_,h8⟩ := mem_SmA.mp hw
  have hi : ∀ y ∈ W, y.lev = x.lev := fun y hy =>
    (nb_lev hz.2 y (hsub hy)).trans (hz.2 x hx).symm
  simp only [dif_pos hx,extractF₁,add_sub_cancel]
  exact (extractQ_limit hn he ho hl h8 hi ht h hg
    (zero_limit F he hl ((tendsto_add_atTop_nat 1).comp ht))).add
      (extractR_limit ho d W (fun _ => ho.pow) (mesh_depth hl ht) h hb)

end
end ConformalQFT.Lattice.Mesh
