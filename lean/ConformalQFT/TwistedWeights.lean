import ConformalQFT.TwistedStep
import ConformalQFT.TwistedRegulator
import ConformalQFT.LatticeOrbit
import ConformalPhi4.Volume.Corners

/-! Passage through a twisted seam for the Wick factors, the six
coefficient subtraction and the intrinsic Sobolev regulator. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open BMS.Order.StepReg.Move
open Volume (Adj Lift reduce rep parent localRing Pol Slice upper lower project block
  pinnedExtract pinnedExtract_eq down reduce_rep siteG G reg offset stretch)
open private translated_qVacuum translated_extractQ translated_clos translated_extractionValue
  translated_potential from ConformalQFT.MeshTranslated
open private probe_translate from ConformalQFT.MeshProbeSymmetry
open private potential_even extract_even from ConformalQFT.MeshEven
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] Mesh.sites

variable {a L H : ℕ} {x : Blk} {φ : Sm} {t : Site}

lemma add_twisted {T : ℝ} {φ ψ : Sm} (hφ : twistedField T φ) (hψ : twistedField T ψ) :
    twistedField T (φ+ψ) := by
  intro y w
  change DCutoff.eval φ _ + DCutoff.eval ψ _ = _ * (DCutoff.eval φ y + DCutoff.eval ψ y)
  rw [hφ,hψ,mul_add]

lemma down_twisted (hl : 0 < L) (e : ℝ) (hp : twistedField a φ) :
    twistedField (↑(a*L):ℝ) (down L e φ) := by
  intro y z
  have he : (L:ℝ)⁻¹ • (y + DCutoff.shift (↑(a*L):ℝ) z) =
      (L:ℝ)⁻¹ • y + DCutoff.shift a z := by
    have h : (L:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    rw [Nat.cast_mul]
    ext i
    change (L:ℝ)⁻¹ * (y i + (a:ℝ)*L*(z i:ℝ)) = (L:ℝ)⁻¹*y i + a * (z i:ℝ)
    field_simp
  change (L:ℝ)^(-scalingDimension e) * DCutoff.eval φ ((L:ℝ)⁻¹ •
    (y + DCutoff.shift (↑(a*L):ℝ) z)) = _ * ((L:ℝ)^(-scalingDimension e) *
      DCutoff.eval φ ((L:ℝ)⁻¹ • y))
  rw [he,hp,mul_left_comm]

lemma offset_twisted (hp : twistedField a φ) (ht : reduce a t = 0) :
    shiftSmooth (offset t) φ = φ ∨ shiftSmooth (offset t) φ = -φ := by
  have hm (i) : (0:ℤ) ≡ t i [ZMOD a] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rw [Int.cast_zero]; exact (congrFun ht i).symm)
  choose z hz using fun i => Int.modEq_iff_add_fac.mp (hm i)
  have h (y : E3) : (φ : E3 → ℝ) (y-offset t) = (-1:ℝ)^(z 1)*(φ : E3 → ℝ) y := by
    have e : DCutoff.euclid y + DCutoff.shift a (-z) = DCutoff.euclid (y-offset t) := by
      ext i
      change y i + (a:ℝ)*((-z i:ℤ):ℝ) = y i-(t i:ℝ)
      rw [hz]; push_cast; ring
    have he := hp (DCutoff.euclid y) (-z)
    rw [e,Pi.neg_apply,zpow_neg,← inv_zpow,inv_neg,inv_one] at he
    exact he
  simp only [neg_one_zpow_eq_ite] at h
  split_ifs at h
  · left; ext y; simpa only [one_mul] using! h y
  · right; ext y; simpa only [neg_one_mul] using! h y

lemma G_twisted [NeZero a] (hp : twistedField a φ) {i : Volume.Site a}
    (hi : Volume.residue a x = i) (κ : ℝ) : G 6 κ φ x = siteG κ φ i := by
  let t := rep i - x.pos
  have ht : reduce a t = 0 := by
    rw [show reduce a t = reduce a (rep i) - Volume.residue a x by funext j; exact Int.cast_sub _ _,
      hi,reduce_rep,sub_self]
  have he : (translateBlock t x).pos = rep i := by
    change x.pos + (rep i - x.pos) = rep i; abel
  have hc : cb (block 0 (rep i)) = cb (translateBlock t x) := by
    unfold cb; rw [he]; rfl
  have hm (b) : qI (block 0 (rep i)) (pa b) φ = qI x (pa b) φ := by
    unfold qI
    rw [hc]
    refine Volume.translate_block_int t x (fun y _ => ?_)
    have h := congrArg (fun ψ : Sm => (ψ:E3 → ℝ) (y+offset t)) (pa_shiftSmooth (offset t) b φ)
    simp only [shiftSmooth_apply,add_sub_cancel_right] at h
    rcases offset_twisted hp ht with h'|h'
    · rw [h'] at h
      rw [h]
    · rw [h',map_neg] at h
      change -((pa b φ:E3 → ℝ) (y+offset t)) = _ at h
      rw [← h,neg_sq]
  simp only [siteG,G,hm]

lemma reg_twisted [NeZero a] (hp : twistedField a φ)
    {X : Finset (Volume.Site a)} {f : Volume.Site a → Volume.Grid} (hx : Lift X f) (κ : ℝ) :
    reg κ X φ = largeReg κ (restrictSmooth 6 (by decide) (X.image (block 0 ∘ f)) φ) := by
  have hi : Set.InjOn (block 0 ∘ f) X := fun _ hu _ hv h => hx.injOn hu hv (congrArg Blk.pos h)
  rw [largeReg_restrictSmooth,prod_image hi]
  exact prod_congr rfl fun i hi => (G_twisted hp (x := block 0 (f i)) (hx.sectionOn i hi) κ).symm

def blockWeight (H : ℕ) (g m : ℂ) (c : ℝ) (φ : Sm) (x : Blk) :=
  Complex.exp (-meshPotential H ∅ g m c (restrictSmooth 6 (by decide) {x} φ))

def siteWeight (a H : ℕ) (g m : ℂ) (c : ℝ) (φ : Sm) (i : Volume.Site a) :=
  blockWeight H g m c φ (block 0 (rep i))

lemma weight_eq [NeZero a] (hH : Odd H) (hp : twistedField a φ) (g m : ℂ) (c : ℝ) (x : Blk) :
    siteWeight a H g m c φ (Volume.residue a x) = blockWeight H g m c φ x := by
  let t := rep (Volume.residue a x) - x.pos
  have ht : reduce a t = 0 := by
    rw [show reduce a t = reduce a (rep (Volume.residue a x)) - Volume.residue a x by
      funext j; exact Int.cast_sub _ _,reduce_rep,sub_self]
  have he : (translateBlock t x).pos = rep (Volume.residue a x) := by
    change x.pos + (rep (Volume.residue a x) - x.pos) = _; abel
  have ht' := translated_potential hH
    (Rel.smooth (σ := 6) (hσ := by decide) t {x} {translateBlock t x} φ)
    (image_singleton ..).symm g m c
  have hh : blockWeight H g m c φ (translateBlock t x) = blockWeight H g m c φ x := by
    unfold blockWeight
    rcases offset_twisted hp ht with h|h
    · rw [h] at ht'
      rw [ht']
    · rw [h,map_neg,potential_even hH] at ht'
      rw [ht']
  rw [← hh]
  unfold siteWeight blockWeight
  rw [meshPotential_smoothField hH (i := 0) (by simp [block]),
    meshPotential_smoothField hH (i := x.lev) (by simp [translateBlock])]
  simp [Mesh.region,he,block]

variable {P : Measure Sm} {U : Moving.State} {b : Coefficients}

lemma probes_move (ho : Odd L) (ht : ∀ a : Site, MeasurePreserving (shiftSmooth (offset a)) P P)
    (hu : RemainderSymmetry L 0 U.R) (hreg : ∀ X, IsPoly L 0 X → Continuous (U.R X))
    (ct : ℝ) (t : Site) (X : Finset Blk) (hx : IsPoly L 0 X) :
    probes U P ct (tr (stretch L t) X) = probes U P ct X :=
  probe_translate hu (stretch L t) (ht _) hx (hreg _ ((poly ho.pos _).mpr hx)) U.g U.m ct

lemma vacuum_move (ho : Odd L) (hH : Odd H) (t : Site)
    (hb : ∀ X, IsPoly L 0 X → b (tr (stretch L t) X) = b X)
    (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (W : Finset Blk) (l : Blk) :
    meshVacuum H L d c v g b (tr t W) (translateBlock t l) = meshVacuum H L d c v g b W l := by
  rw [meshVacuum,meshVacuum,translated_qVacuum (hH.mul ho)]
  exact congrArg (_ + ·) (translated_clos ho t W l b hb
    (fun r _ => wickConstant ((L:ℝ)^(-(2*d))*c) r)
    (fun r _ => wickConstant ((L:ℝ)^(-(2*d))*c) r) (fun _ _ _ => rfl))

def extraction (H L : ℕ) (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (b : Coefficients)
    (φ : Sm) (W : Finset Blk) (l : Blk) :=
  meshExtract H L d c v g b W (restrictSmooth 6 (by decide) {l} φ)

lemma extraction_move (ho : Odd L) (hH : Odd H) (hp : twistedField a φ) (ht : reduce a t = 0)
    (hb : ∀ X, IsPoly L 0 X → b (tr (stretch L t) X) = b X)
    (d c : ℝ) (v : ℕ → Site → ℝ) (g : ℂ) (W : Finset Blk) (l : Blk) :
    extraction H L d c v g b φ (tr t W) (translateBlock t l) = extraction H L d c v g b φ W l := by
  have hr := Rel.smooth (σ := 6) (hσ := by decide) t {l} {translateBlock t l} φ
  let ψ := restrictSmooth 6 (by decide) {translateBlock t l} (shiftSmooth (offset t) φ)
  have heq : extraction H L d c v g b φ (tr t W) (translateBlock t l) =
      meshExtract H L d c v g b (tr t W) ψ := by
    unfold ψ
    rcases offset_twisted hp ht with h|h
    · rw [h]; rfl
    · rw [h,map_neg,extract_even hH ho]; rfl
  rw [heq,extraction,meshExtract,meshExtract]
  have hr' : Rel t (restrictSmooth 6 (by decide) {l} φ) ψ := hr
  rw [translated_extractQ (hH.mul ho) hr']
  refine congrArg (_ + ·) (translated_clos ho t W l b hb
    (fun r x => (∑ z ∈ sites H x.pos, extractionValue H L d r ψ z) / (H:ℂ)^3)
    (fun r x => (∑ z ∈ sites H x.pos, extractionValue H L d r
      (restrictSmooth 6 (by decide) {l} φ) z) / (H:ℂ)^3) ?_)
  exact fun r x hx => congrArg (· / (H:ℂ)^3) (translated_extractionValue ho hH hr d r x hx)

end
end ConformalQFT.Lattice.Mesh.Quotient
