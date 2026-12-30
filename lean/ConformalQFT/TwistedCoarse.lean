import ConformalQFT.TwistedSlice
import ConformalQFT.MeshUpdate

/-! The uncovered weight after division by the scalar vacuum is the
Wick weight at the next depth, on every cell of the quotient. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (reduce rep parent localRing Pol Slice upper lower project block down reduce_rep
  offset small_prod small)
open scoped SchwartzMap Real FourierTransform ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000
set_option Elab.async false
attribute [local irreducible] Mesh.sites System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos
local instance (priority := high) coarseEq (n : ℕ) : DecidableEq (Volume.Site n) :=
  Classical.typeDecidableEq _

variable {a L : ℕ} [NeZero a] {g m : ℝ} {φ : Sm}

lemma coarse_weight {S : System} [NeZero S.L] (k : ℕ) (hsize : 29 ≤ a)
    (ht : ∀ z : Site, MeasurePreserving (shiftSmooth (offset z)) (S.P k) (S.P k))
    (h : S.Tuned g m) (hp : twistedField a φ) (i : Volume.Site a) :
    let x := upper rep i
    (slice S g m k a φ).coarse i = (slice S g m k a φ).grouped i *
      Complex.exp (∑ W ∈ sm S.L x, (localFull S g m k φ W x - localZero S g m k W x)) := by
  intro x
  let t := slice S g m k a φ
  have hx : x.lev = 1 := rfl
  have hi : Volume.residue a x = i := reduce_rep i
  have hv : t.vac i = ∏ W ∈ sm S.L x, Complex.exp (t.F₀ (project a W) i) := by
    rw [small_prod hsize S.odd.pos x (fun W => Complex.exp (t.F₀ W i)),hi]
    unfold Slice.vac
    congr!
  have hf : Extraction.newW t.grouped t.factor (small a) i =
      t.grouped i * ∏ W ∈ sm S.L x, t.factor (project a W) i := by
    rw [small_prod hsize S.odd.pos x (fun W => t.factor W i),hi]
    unfold Extraction.newW
    congr!
  have h₁ : (∏ W ∈ sm S.L x, t.factor (project a W) i) =
      t.vac i * Complex.exp (∑ W ∈ sm S.L x, (localFull S g m k φ W x - localZero S g m k W x)) := by
    rw [hv,Complex.exp_sum,← prod_mul_distrib]
    refine prod_congr rfl fun W hw => ?_
    have h₀ : t.F₀ (project a W) (Volume.residue a x) = localZero S g m k W x :=
      zero_lift k hsize ht h φ hx hw
    have h' : t.F₀ (project a W) (Volume.residue a x) + t.F₁ (project a W) (Volume.residue a x) =
        localFull S g m k φ W x := full_lift k hsize ht h hp hx hw
    rw [hi] at h₀ h'
    rw [← Complex.exp_add,h₀,add_sub_cancel,Slice.factor,h']
  change t.coarse i = t.grouped i * _
  rw [Slice.coarse,hf,h₁,mul_left_comm (t.grouped i),inv_mul_cancel_left₀ (t.vac_ne i)]

variable {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hK : ∀ t, K (-t) = K t)
    (hr : ∀ n : ℕ, n ≤ 20 → ∀ t : ℝ, HasSum (fun z : ℤ => K (t-z) * (z:ℝ)^n) (t^n))
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Set.Ioi (0:ℝ), t * F t ^ 2) = 1)
    {ε κ c : ℝ} (he : ε ∈ Set.Ioc (0:ℝ) (1/5)) (ho : Odd L)

theorem coarse (hk : κ ∈ Set.Ioc 0
    (potential_update hs hK hr hB hF hn 10 6 (by decide) (by decide) (by decide)).choose)
    (k : ℕ) (hsize : 29 ≤ a) (hp : twistedField a φ) :
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    S.Tuned g m → 0 < (S.stage g k).h →
    (slice S g m k a φ).coarse = weights S g m (k+1) a φ := by
  intro S _ h hh
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast ho.pos
  have ht (z : Site) : MeasurePreserving (shiftSmooth (offset z)) (S.P k) (S.P k) :=
    noise_shift hs hn (power_interval he) hL k z
  have hb := (h k).2.1
  have hu := (potential_update hs hK hr hB hF hn 10 6 (by decide) (by decide) (by decide)).choose_spec.2
    κ hk L ho ε he k (S.stage g k).h hh (S.run g m k) hb.1.2.2.1 hb.1.2.2.2
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.2.2.2.1)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb.2.2.2.2)
  funext i
  let x := upper rep i
  have hw := weight_eq (H := depth S (k+1)) S.odd.pow hp
    (S.run g m (k+1)).g (S.run g m (k+1)).m (C S (k+1) 0) x
  rw [show Volume.residue a x = i from reduce_rep _] at hw
  rw [coarse_weight k hsize ht h hp,grouped S g m k hp,weights,hw,blockWeight,
    ← Complex.exp_add,neg_add_eq_sub,← neg_sub]
  refine congrArg Complex.exp (congrArg Neg.neg ?_)
  rw [show depth S (k+1) = depth S k*S.L from pow_succ ..,System.run]
  exact (hu x rfl (restrictSmooth 6 (by decide) {x} φ)).symm

end
end ConformalQFT.Lattice.Mesh.Quotient
