import ConformalQFT.TwistedValue

/-! Iteration up to an arbitrary stopping level. Equal scalar factors
cancel at each step. The last quotient is an integral in a box of
fixed size, with a mesh that may still vary. -/
namespace ConformalQFT.Lattice.Mesh.Quotient
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities Local Carries regionAt nextRegion down)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential meshVacuum meshExtract
  Shell.covariance Shell.fluctuation Volume.lifted FSp.clos

variable {q : ℕ} [NeZero q] {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] (hq : Odd q) (g m : ℝ)

def reads (P : Measure Sm) (Z W : Sm → ℂ) (r : ℂ) :=
  Integrable Z P ∧ Integrable W P ∧ (∫ φ, Z φ ∂P) ≠ 0 ∧
    r = (∫ φ, W φ ∂P) / ∫ φ, Z φ ∂P

omit [NeZero q] [NeZero S.L] in
lemma integrate_to {l n : ℕ} {F G : Sm → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hi : Integrable F (remainderLaw hs S hq l (n+1)))
    (he : ∀ φ, twistedField (side q S.L n) φ →
      (∫ ζ, F (down S.L S.ε φ+ζ) ∂fluctuationLaw hs S hq l n) = c * G φ) :
    Integrable G (remainderLaw hs S hq (l+1) n) ∧
    (∫ φ, F φ ∂remainderLaw hs S hq l (n+1)) =
      c * ∫ φ, G φ ∂remainderLaw hs S hq (l+1) n := by
  obtain ⟨hi',he'⟩ := integrate_step hs S hq hi
  have hh := (remainder_twisted hs S hq (l+1) n).mono he
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) G).mp (hi'.congr hh),?_⟩
  rw [he',← integral_const_mul]
  exact integral_congr_ae hh

omit [NeZero q] [NeZero S.L] in
lemma read_step {l n : ℕ} {Z W Z' W' : Sm → ℂ} {c r : ℂ} (hc : c ≠ 0)
    (h : reads (remainderLaw hs S hq l (n+1)) Z W r)
    (hz : ∀ φ, twistedField (side q S.L n) φ →
      (∫ ζ, Z (down S.L S.ε φ+ζ) ∂fluctuationLaw hs S hq l n) = c * Z' φ)
    (hw : ∀ φ, twistedField (side q S.L n) φ →
      (∫ ζ, W (down S.L S.ε φ+ζ) ∂fluctuationLaw hs S hq l n) = c * W' φ) :
    reads (remainderLaw hs S hq (l+1) n) Z' W' r := by
  obtain ⟨hi,he⟩ := integrate_to hs S hq hc h.1 hz
  obtain ⟨hi',he'⟩ := integrate_to hs S hq hc h.2.1 hw
  refine ⟨hi,hi',right_ne_zero_of_mul (he.symm.trans_ne h.2.2.1),?_⟩
  rw [h.2.2.2,he,he',mul_div_mul_left _ _ hc]

def readAt (k : ℕ) (B : Finset Blk) (j : Sm → ℝ) (ψ : ℕ → Sm) (i n : ℕ) (r : ℂ) :=
  let ha := side_odd hq S.odd n
  reads (remainderLaw hs S hq (k+i) n) (gas hs S g m (k+i) ha)
    (value hs S g m (k+i) ha (source S.L S.ε j i) (march hs S g m k B j ψ i ha)) r

variable {k : ℕ} {B : Finset Blk} {j : Sm → ℝ} {ψ : ℕ → Sm} {r : ℂ}

lemma read_start {n : ℕ} (hl : Local (torus hs S g m k (side_odd hq S.odd n)))
    (ho : Outside (side q S.L n) B (ψ (side q S.L n)))
    (h : reads (remainderLaw hs S hq k n) (gas hs S g m k (side_odd hq S.odd n))
      (dressed hs S g m k (side_odd hq S.odd n) j (ψ (side q S.L n))) r) :
    readAt hs S hq g m k B j ψ 0 n r := by
  simp only [readAt,Nat.add_zero,source,march_zero hs S g m k _ hl ho]
  exact h

lemma read_next {i n : ℕ} (h : readAt hs S hq g m k B j ψ i (n+1) r)
    (hz : ∀ φ, twistedField (side q S.L n) φ →
      let ha := side_odd hq S.odd n
      (∫ ζ, gas hs S g m (k+i) (ha.mul S.odd) (down S.L S.ε φ+ζ) ∂shell hs S (k+i) ha) =
        vac S g m (k+i) (side q S.L n) * gas hs S g m (k+i+1) ha φ)
    (hw : ∀ φ, twistedField (side q S.L n) φ →
      let ha := side_odd hq S.odd n
      let p := march hs S g m k B j ψ i (ha.mul S.odd)
      let f := source S.L S.ε j i
      (∫ ζ, value hs S g m (k+i) (ha.mul S.odd) f p (down S.L S.ε φ+ζ) ∂shell hs S (k+i) ha) =
        vac S g m (k+i) (side q S.L n) * value hs S g m (k+i+1) ha (f ∘ down S.L S.ε)
          (transfer hs S g m (k+i) ha (regionAt S.L B i) f p) φ) :
    readAt hs S hq g m k B j ψ (i+1) n r := by
  unfold readAt at h ⊢
  simp only [source,march]
  exact read_step hs S hq (vac_ne S g m (k+i) (side q S.L n)) h hz hw

theorem read_end (n : ℕ)
    (h : readAt hs S hq g m k B j ψ 0 n r)
    (hstep : ∀ i l, i+(l+1) = n → readAt hs S hq g m k B j ψ i (l+1) r →
      readAt hs S hq g m k B j ψ (i+1) l r) :
    reads (End.law hs S.F (power S.ε) hq (S.odd.pow (n := k+n)))
      (gas hs S g m (k+n) hq) (value hs S g m (k+n) hq (source S.L S.ε j n)
        (march hs S g m k B j ψ n hq)) r := by
  have aux (i l : ℕ) (he : i+l = n) : readAt hs S hq g m k B j ψ i l r := by
    induction i generalizing l with
    | zero => rw [zero_add] at he; rwa [he]
    | succ i ih => exact hstep i l (by omega) (ih (l+1) (by omega))
  have ht := aux n 0 (Nat.add_zero _)
  simp only [readAt,remainder_end] at ht
  exact ht

end
end ConformalQFT.Lattice.Mesh.Quotient
