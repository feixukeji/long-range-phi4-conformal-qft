import ConformalQFT.BridgeSlice

/-! The pinned extraction and the uncovered weight for a single shell.
The potential in the grouped fibre uses the rescaled outgoing
covariance. Vacuum division cancels exactly the constant counterterm. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Slice rep upper reduce_rep residue project down bare_potential pinnedExtract_eq
  offset_periodic translate_F₀ translate_F₁ small_prod small)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

local instance (priority := high) siteEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

/-- The volume sums use classical equality on sites. Keep the default
finite equality available at the public interface. -/
lemma parent_subset {a L : ℕ} {d d' : DecidableEq (Volume.Site a)}
    {Y : Finset (Volume.Site (a*L))} {X : Finset (Volume.Site a)}
    (h : @Finset.image _ _ d (Volume.parent a L) Y ⊆ X) :
    @Finset.image _ _ d' (Volume.parent a L) Y ⊆ X := by
  rwa [Subsingleton.elim d' d]

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  (A : D.Dynamics P ε) (J : A.S.rg.Shell) (y : A.S.rg.Point) {a : ℕ} [NeZero a]
  {φ : Sm} {l : Blk} {W : Finset Blk}

lemma shell_est :
    LocalEstimates N.K₁ P.K₀ P.Kv P.CL P.A P.κ P.κ' P.c (1/8) P.G
      6 P.L (by decide) ε (D.center P.L ε) 0 J.D J.M :=
  (P.est ε ⟨A.S.small.range.1,A.S.small.bms⟩ _ A.S.range J.D J.M).1

lemma input_g : (↑(A.S.rg.gbar + y.1) : ℂ) = (A.S.rg.input y).g :=
  Complex.ofReal_add _ _

lemma input_m : (↑y.2.1 : ℂ) = (A.S.rg.input y).m := rfl

abbrev layer :=
  Mesh.Quotient.Ordinary.continuousLayer P.L ε J.D.cov J.M.P (A.S.rg.input y)

def zeroTerm := stepF₀ P.L ε J.D.cov J.M.P (A.S.rg.input y)

def fieldTerm (φ : Sm) (W : Finset Blk) (l : Blk) :=
  stepF₁ P.L ε J.D.cov J.M.P (A.S.rg.input y) W l (restrictSmooth 6 (by decide) {l} φ)

lemma block_weight (hp : φ ∈ DCutoff.periodicSet a) (x : Blk) :
    (portion A J y a φ).blockV x = (layer A J y).tilde (down P.L ε φ) x := by
  have hψ : down P.L ε φ ∈ DCutoff.periodicSet (↑(a*P.L):ℝ) := by
    rw [Nat.cast_mul]; exact Volume.down_periodic P.odd.pos hp _
  have h := bare_potential (by decide : 2 ≤ 6) (Nat.mul_pos (NeZero.pos a) P.odd.pos) hψ
    (A.S.rg.gbar + y.1) y.2.1 ((P.L:ℝ)^(-(2*dim ε))*J.D.cov.Cp 0) x
  rw [input_g A y,input_m A y] at h
  exact h

section
variable (ha : 29 ≤ a) (h : A.S.rg.Adm (A.S.rg.input y))
include ha h

lemma zero_lift (φ : Sm) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (portion A J y a φ).F₀ (project a W) (residue a l) = zeroTerm A J y W l :=
  pinnedExtract_eq (F := zeroTerm A J y) ha P.odd.pos hl hw
    (fun t _ => translate_F₀ (M := J.M) P.odd h t W l)

lemma field_lift (hp : φ ∈ DCutoff.periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (portion A J y a φ).F₁ (project a W) (residue a l) = fieldTerm A J y φ W l := by
  refine pinnedExtract_eq (F := fieldTerm A J y φ) ha P.odd.pos hl hw ?_
  intro t ht
  have he := translate_F₁ (M := J.M) P.odd h t W l φ
  rw [offset_periodic hp ht] at he
  exact he

lemma vacuum_lift (φ : Sm) (hl : l.lev = 1) :
    (portion A J y a φ).blockE l = (layer A J y).E l :=
  sum_congr rfl fun _ hw => zero_lift A J y ha h φ hl hw

lemma extract_lift (hp : φ ∈ DCutoff.periodicSet a) (hl : l.lev = 1) (hw : W ∈ sm P.L l) :
    (portion A J y a φ).blockF W l = (layer A J y).F φ W l :=
  congrArg₂ (· + ·) (zero_lift A J y ha h φ hl hw) (field_lift A J y ha h hp hl hw)

omit ha [NeZero a] in
lemma couplings :
    let u := A.S.rg.input y
    nextCouplings P.L (scalingDimension ε) J.D.cov u.g u.m (stepRCoef P.L ε J.D.cov J.M.P u) =
      ((A.S.rg.input (J.flow.f y)).g,(A.S.rg.input (J.flow.f y)).m) := by
  dsimp only
  rw [J.flow_eq h]
  unfold stepRCoef
  rw [show -(3-ε)/2 = -(2*scalingDimension ε) by unfold scalingDimension; ring]
  rfl

end

variable [NeZero P.L] (ha : 29 ≤ a) (h : A.S.rg.Adm (A.S.rg.input y))

lemma grouped (hp : φ ∈ DCutoff.periodicSet a) (i : Volume.Site a) :
    (portion A J y a φ).grouped i =
      Complex.exp (-coarsePotential P.L ε J.D.cov (A.S.rg.input y).g (A.S.rg.input y).m
        (restrictSmooth 6 (by decide) {upper rep i} φ)) := by
  have hi : Volume.Lift {i} rep := by
    refine ⟨fun _ _ => reduce_rep _,?_⟩
    intro x hx z hz _
    rw [mem_singleton.mp hx,mem_singleton.mp hz]
    exact ConformalPhi4.Lattice.touch_refl _
  have hk : ((univ : Finset (Volume.Site (a*P.L))).filter (fun x => Volume.parent a P.L x = i)).image
      (Volume.lower P.L rep) = kids P.L {upper rep i} := by
    simpa only [Volume.children,mem_singleton,image_singleton] using! Volume.children_kids P.odd hi
  have hf := Volume.fibre_potential P.odd (l := upper rep i) rfl (by decide : 2 ≤ 6)
    φ ε J.D.cov (A.S.rg.gbar + y.1) y.2.1
  rw [input_g A y,input_m A y] at hf
  rw [← hf,← sum_neg_distrib,Complex.exp_sum,← hk,prod_image (Volume.lower_inj reduce_rep).injOn]
  refine prod_congr rfl fun x _ => ?_
  have hv := block_weight A J y hp (Volume.lower P.L rep x)
  rw [Slice.blockV,Volume.residue_lower reduce_rep] at hv
  exact hv

include ha h in
theorem coarse (φ : Sm) (hp : φ ∈ DCutoff.periodicSet a) :
    (portion A J y a φ).coarse = onSite A (J.flow.f y) (J.D.cov.Cp 0) φ := by
  funext i
  let s := portion A J y a φ
  let l := upper rep i
  have hl : l.lev = 1 := rfl
  have hi : residue a l = i := reduce_rep i
  have hv : s.vac i = ∏ W ∈ sm P.L l, Complex.exp (s.F₀ (project a W) i) := by
    rw [small_prod ha P.odd.pos l (fun W => Complex.exp (s.F₀ W i)),hi]
    unfold Slice.vac
    congr!
  have hf : Extraction.newW s.grouped s.factor (small a) i =
      s.grouped i * ∏ W ∈ sm P.L l, s.factor (project a W) i := by
    rw [small_prod ha P.odd.pos l (fun W => s.factor W i),hi]
    unfold Extraction.newW
    congr!
  have hf' : (∏ W ∈ sm P.L l, s.factor (project a W) i) =
      (∏ W ∈ sm P.L l, Complex.exp (s.F₀ (project a W) i)) *
        Complex.exp (∑ W ∈ sm P.L l, fieldTerm A J y φ W l) := by
    rw [Complex.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl fun W hw => ?_
    have hw' := field_lift A J y ha h hp hl hw
    rw [hi] at hw'
    rw [← Complex.exp_add,← hw']; rfl
  have hu := potential_nextCouplings (shell_est A J) P.odd (A.S.rg.input y) h hl
    (restrictSmooth 6 (by decide) {l} φ)
  dsimp only at hu
  erw [couplings A J y h] at hu
  change s.coarse i = _
  rw [Slice.coarse,hf,hf',← hv,mul_left_comm (s.grouped i),inv_mul_cancel_left₀ (s.vac_ne i)]
  have hs := grouped A J y hp i
  change s.grouped i = _ at hs
  have hw := bare_potential (by decide : 2 ≤ 6) (NeZero.pos a) hp
    (A.S.rg.gbar + (J.flow.f y).1) (J.flow.f y).2.1 (J.D.cov.Cp 0) l
  rw [show Volume.reduce a l.pos = i from hi,input_g A _,input_m A _] at hw
  rw [hs,← Complex.exp_add,onSite,hw]
  erw [hu,neg_sub,sub_eq_add_neg,add_comm]
  rfl

end
end ConformalQFT.Lattice.Bridge
