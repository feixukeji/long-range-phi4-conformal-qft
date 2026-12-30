import ConformalQFT.WeakExtraction

/-! Convergence of products of activities on disjoint patches. The
regulator for the product is evaluated once on the occupied set. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling Classical Finset
open Polymer Reblock Extraction Joint
open scoped ENNReal SchwartzMap Real FourierTransform
open private BMS.Order.Fluct.cell BMS.Order.Fluct.reg_prod from ConformalPhi4.BMS.FluctuationProduct
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option Elab.async false

variable {ι : Type} {l : Filter ι} {X : Finset Blk} {L : ℕ} {κ α ε : ℝ}

lemma continuous_of_varies [l.NeBot] {E : Type} [TopologicalSpace E] {f : ι → E → ℂ}
    {g : E → ℂ} (hv : WeakAverage.Varies l f g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun δ hd => ?_
  have hu : {p : ι × E | dist (f p.1 p.2) (g x) < δ/2} ∈ l ×ˢ 𝓝 x :=
    Metric.tendsto_nhds.mp (hv x) (δ/2) (by positivity)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hu
  filter_upwards [ht] with y hy
  have hg : Tendsto (fun i => f i y) l (𝓝 (g y)) :=
    (hv y).comp (tendsto_id.prodMk tendsto_const_nhds)
  exact lt_of_le_of_lt (b := δ/2) (le_of_tendsto (hg.dist tendsto_const_nhds)
    (eventually_of_mem hs fun i hi => le_of_lt (hst (a := (i,y)) ⟨hi,hy⟩))) (by linarith)

def PatchLimit (l : Filter ι) (κ α : ℝ) (f : ι → Patch X → ℂ) (g : Patch X → ℂ) :=
  WeakAverage.Varies l f g ∧ ∃ M ≥ (0:ℝ), ∀ᶠ i in l, Continuous (f i) ∧
    ∀ ζ, ‖f i ζ‖ ≤ M * fluctReg (3*κ) α ζ

lemma patch_zero (l : Filter ι) (κ α : ℝ) (X : Finset Blk) :
    PatchLimit (X := X) l κ α (fun _ _ => 0) (fun _ => 0) :=
  ⟨fun _ => tendsto_const_nhds,0,le_rfl,Eventually.of_forall fun _ =>
    ⟨continuous_const,fun _ => by simp⟩⟩

abbrev Pieces := ∀ a : Label, Patch (site a) → ℂ
def readPiece (S : Finset Label) (f : Pieces) (a : Label) (ζ : Patch (occ S)) : ℂ :=
  if h : site a ⊆ occ S then f a (restrictField h ζ) else 0

def familyValue (S : Finset Label) (f : Pieces) (ζ : Patch (occ S)) : ℂ :=
  ∏ a ∈ S, readPiece S f a ζ

lemma family_limit (ho : Odd L) {S : Finset Label} (hc : Ok (Tch L) S)
    {f : ι → Pieces} {g : Pieces} (h : ∀ a, PatchLimit l κ α (fun i => f i a) (g a)) :
    PatchLimit l κ α (fun i => familyValue S (f i)) (familyValue S g) := by
  constructor
  · intro ζ
    refine tendsto_finsetProd S fun a ha => ?_
    have hy := subset_site ha
    simp only [readPiece,dif_pos hy]
    exact ((h a).1 (restrictField hy ζ)).comp
      (tendsto_fst.prodMk ((continuous_restrictField hy).continuousAt.tendsto.comp tendsto_snd))
  choose b hb H using fun a => (h a).2
  refine ⟨∏ a ∈ S, b a,prod_nonneg fun a _ => hb a,?_⟩
  filter_upwards [(eventually_all_finset S).mpr (fun a _ => H a)] with i hi
  constructor
  · unfold familyValue
    refine continuous_finsetProd S fun a ha => ?_
    change Continuous (fun ζ => readPiece S (f i) a ζ)
    simp only [readPiece,dif_pos (subset_site ha)]
    exact (hi a ha).1.comp (continuous_restrictField _)
  intro ζ
  let c := BMS.Order.Fluct.cell true (3*κ) α ζ ζ
  have he : fluctReg (3*κ) α ζ = ∏ a ∈ S, ∏ x ∈ site a, c x := by
    rw [← prod_biUnion (site_disjoint ho.pos hc),Joint.sites]
    exact BMS.Order.Fluct.reg_prod true (3*κ) α ζ ζ (Subset.refl _)
  rw [familyValue,norm_prod,he,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun a ha => ?_
  have hy := subset_site ha
  rw [readPiece,dif_pos hy]
  have hr : fluctReg (3*κ) α (restrictField hy ζ) = ∏ x ∈ site a, c x :=
    BMS.Order.Fluct.reg_prod true (3*κ) α ζ ζ hy
  rw [← hr]
  exact (hi a ha).2 _

def fromK (f : Pieces) (X : Finset Blk) (ζ : Sm) := f (.inl X) (restrict X ζ)
def fromP (f : Pieces) (x : Blk) (ζ : Sm) := f (.inr x) (restrict {x} ζ)

lemma family_eq (S : Finset Label) (f : Pieces) (ζ : Sm) :
    familyValue S f (restrict (occ S) ζ) =
      (∏ X ∈ S.toLeft, fromK f X ζ) * ∏ x ∈ S.toRight, fromP f x ζ := by
  unfold familyValue
  conv_lhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
  rw [prod_disjSum]
  refine congrArg₂ (· * ·) (prod_congr rfl fun X hx => ?_) (prod_congr rfl fun x hx => ?_)
  · rw [readPiece,dif_pos (subset_site (mem_toLeft.mp hx))]
    simp only [restrict,restrictField_restrictSmooth]
    rfl
  · rw [readPiece,dif_pos (subset_site (mem_toRight.mp hx))]
    simp only [restrict,restrictField_restrictSmooth]
    rfl

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (hl : 1 < (L:ℝ))
    {P : Measure Sm} [IsProbabilityMeasure P]
    (hP : Shell.Gaussian (Shell.limitKernel F (power ε) (Set.Ioc 1 L)) P)

include hP in
theorem fluct_limit [l.NeBot] (hk : κ ∈ Set.Ioc 0 (patch_cost hs hr hB hF hn).choose)
    (ho : Odd L) {k : ι → ℕ} (ht : Tendsto k l atTop)
    {f : ι → Pieces} {g : Pieces}
    (h : ∀ a, PatchLimit l κ (fluctuationStrength L ε κ) (fun i => f i a) (g a))
    {v : ι → Blk → ℂ} {v' : Blk → ℂ}
    (hv : ∀ x, Tendsto (fun i => v i x) l (𝓝 (v' x)))
    {Λ : Finset Blk} (hΛ : ∀ x ∈ Λ, x.lev = 0) (Z : Finset Blk) :
    Tendsto (fun i => fluctStep L (noise hs hn (power_interval he) hl.le (k i)) Λ
      (v i) (fromK (f i)) (fromP (f i)) Z) l
      (𝓝 (fluctStep L P Λ v' (fromK g) (fromP g) Z)) := by
  unfold fluctStep 𝒮 Extraction.act
  refine tendsto_finsetSum _ fun S hS => ?_
  by_cases hc : Ok (Tch L) S
  swap
  · simp only [wgt,if_neg hc]; exact tendsto_const_nhds
  have hsub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hS).1).1
  have hx : ∀ x ∈ occ S, x.lev = 0 := by
    intro x hx
    apply hΛ
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨Y,hY,hy⟩ := mem_U.mp hx
      have hm : Y ∈ polys Λ := by simpa using hsub (mem_toLeft.mp hY)
      exact (mem_polys.mp hm).1 hy
    · simpa using hsub (mem_toRight.mp hx)
  obtain ⟨hvar,M,_,hM⟩ := family_limit ho hc h
  have hb (j) := (patch_cost hs hr hB hF hn).choose_spec.2 κ hk hl he (occ S) hx j
  have hlim := dominated_average hs hr hB hF hn he hl hP ht (continuous_of_varies hvar) hvar hM
    (C := 2^(occ S).card) (fun j => ⟨(hb j).1,(hb j).2.1⟩)
  simp only [family_eq] at hlim
  simp only [wgt,if_pos hc,Pi.mul_apply,Finset.prod_apply]
  exact hlim.mul (tendsto_finsetProd _ fun x _ => hv x)

end
end ConformalQFT.Lattice.Mesh
