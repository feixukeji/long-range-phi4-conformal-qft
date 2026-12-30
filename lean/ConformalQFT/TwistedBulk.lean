import ConformalQFT.TwistedSlice

/-! Whole-space bulk activity in normalized coordinates. Relabelling an
output back to level zero preserves the ordered mesh pairs as well as
the potential. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Adj Lift reduce rep parent localRing Pol Slice upper lower project block down reduce_rep
  offset small_prod small)
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
set_option Elab.async false
attribute [local irreducible] Mesh.sites Shell.covariance Shell.fluctuation FSp.clos

variable {X : Finset Blk} {H L i : ℕ}

lemma region_layer (j H : ℕ) (X : Finset Blk) :
    region H (X.image (blockAtLayer j)) = region H X := by
  ext z
  simp only [region,mem_biUnion,mem_image,exists_exists_and_eq_and,blockAtLayer]

lemma pairs_layer (hH : Odd H) (hx : ∀ x ∈ X, x.lev = i) (j : ℕ) :
    pairs H j (X.image (blockAtLayer j)) = pairs H i X := by
  ext p
  rw [pairs_mem hH,pairs_mem hH]
  have ht (i j : ℕ) : (pairSupport H i p).image (blockAtLayer j) = pairSupport H j p := by
    simp only [pairSupport,image_insert,image_singleton]; rfl
  constructor
  · intro he
    rw [← ht j i,he,image_image]
    exact (image_congr (f := blockAtLayer i ∘ blockAtLayer j) (g := id)
      (fun x h => Blk.ext (hx x h).symm rfl)).trans image_id
  intro he
  rw [← ht i j,he]

lemma read_smooth (hH : Odd H) (hx : IsPoly L i X) (φ : Sm)
    {z : Site} (hz : z ∈ region H X) :
    readSite H (restrictSmooth 6 (by decide) X φ) z = (φ : E3 → ℝ) (point H z).ofLp := by
  obtain ⟨x,hx',hz⟩ := mem_biUnion.mp hz
  rw [readSite,QEstimate.inside hx ⟨x,hx'⟩ (point_in_cb hH x hz)]
  exact sampleValue_smooth hH φ ⟨x,hx'⟩ hz

lemma weighted_layer (hH : Odd H) (ho : Odd L) (hx : IsPoly L i X) (j : ℕ) (φ : Sm)
    (g m : ℂ) (c : Site → ℝ) (w : Kernels) :
    Q.weighted H L j g m c w (restrictSmooth 6 (by decide) (X.image (blockAtLayer j)) φ) =
      Q.weighted H L i g m c w (restrictSmooth 6 (by decide) X φ) := by
  have hy := isPoly_blockAtLayer (j := j) ho.pos hx
  simp only [Q.weighted,meshQ,if_pos hy,if_pos hx,meshPotential_smoothField hH hy.2,
    meshPotential_smoothField hH hx.2,region_layer,pairs_layer hH hx.2]
  congr 3
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hz,ht⟩ := mem_product.mp (mem_filter.mp hp).1
  have h (z) (h : z ∈ region H X) :
      readSite H (restrictSmooth 6 (by decide) (X.image (blockAtLayer j)) φ) z =
        readSite H (restrictSmooth 6 (by decide) X φ) z :=
    (read_smooth hH hy φ (by rwa [region_layer])).trans (read_smooth hH hx φ h).symm
  rw [pairValue,pairValue,h _ hz,h _ ht]

def bulk (S : System) (g m : ℝ) (k : ℕ) : Moving.Rem :=
  (S.run g m k).activity (depth S k) S.L 0 (C S k)

def evalBulk (S : System) (g m : ℝ) (k : ℕ) (X : Finset Blk) (φ : Sm) :=
  bulk S g m k X (restrictSmooth 6 (by decide) X φ)

variable {S : System} {g m : ℝ}

lemma bare_zero (S : System) (g m : ℝ) (X : Finset Blk) (φ : Sm) :
    evalBulk S g m 0 X φ = 0 := by
  rw [evalBulk,bulk,System.run,bare_activity]

lemma bulk_supported (h : S.Tuned g m) (k : ℕ) : SupportedOnPolymers S.L 0 (bulk S g m k) := by
  intro Y hy φ
  simp only [bulk,Input.activity,Q.weighted,meshQ,if_neg hy,zero_mul,(h k).2.1.1.2.1 _ hy,add_zero]

lemma bulk_update (S : System) (g m : ℝ) (k : ℕ) (hx : IsPoly S.L 0 X) (φ : Sm) :
    evalBulk S g m (k+1) X φ = Step.path S.F (power S.ε) S.odd k (S.P k) (S.run g m k) 1
      (X.image (blockAtLayer 1)) (restrictSmooth 6 (by decide) (X.image (blockAtLayer 1)) φ) := by
  rw [← meshStep_activity]
  let v := meshStep S.F (power S.ε) S.odd k (S.P k) (S.run g m k)
  have ht := weighted_layer (H := S.L^(k+1)) S.odd.pow S.odd hx 1 φ v.g v.m (C S (k+1)) v.w
  change _ = v.activity (S.L^(k+1)) S.L 1 (C S (k+1)) _ _
  rw [Input.activity,ht]
  simp only [evalBulk,bulk,System.run,System.step,advance,Input.activity,relabelRemainder,dif_pos hx,
    layerFieldEquiv_restrictSmooth,depth,v]

lemma bulk_regular {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ho : Odd L) (k : ℕ) (Y : Finset Blk) :
    let T := actual hs hn ho he κ c
    T.Tuned g m → Regular (bulk T g m k Y) := by
  intro T h
  by_cases hy : IsPoly L 0 Y
  swap
  · rw [funext (bulk_supported h k Y hy)]
    exact Regular.const _
  obtain ⟨A,_,H⟩ := uniform_control hB hF hn
  obtain ⟨_,hw,hc,_⟩ := H _ (power_interval he) L ho.pos k
  have hd : A ≤ max A 1 := le_max_left ..
  have ht : TraceBound 6 (by decide) Y := trace_bound_uniform (by decide)
  have hb := (h k).2.1.1
  have hw' : KernelBound (L^k) (max A 1) (T.run g m k).w := by
    rw [hb.1]; exact Contour.kernel_mono hw hd
  have hq := Q.activity 9 ho.pow ho.pos 0 ht (le_max_right ..) hw'
    (C := C T k) (fun z => ⟨(hc z).1.trans hd,(hc z).2.trans
      (mul_le_mul_of_nonneg_right hd (sq_nonneg _))⟩) (T.run g m k).g
  have hf : BMS.Order.StepReg.Reg 9 (bulk T g m k Y) := by
    refine BMS.Order.StepReg.Reg.add (BMS.Order.StepReg.Reg.mul hq
      (potential_reg 9 ho.pow (by decide) ∅ _ _ _).neg.exp) ?_
    obtain ⟨R,hR⟩ := hb.2.2.2 Y hy
    exact ⟨⟨R.toFun,R.smooth.of_le (by norm_num),
      fun j hj => R.finiteSharp j (by omega),fun j hj => R.continuousSharp j (by omega)⟩,hR⟩
  obtain ⟨A,hA⟩ := hf
  exact ⟨BMS.Order.nine A,hA⟩

end
end ConformalQFT.Lattice.Mesh.Quotient
