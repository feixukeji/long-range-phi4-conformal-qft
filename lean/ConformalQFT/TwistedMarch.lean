import ConformalQFT.TwistedMajorant
import ConformalQFT.TwistedComparison
import ConformalQFT.TwistedLast

/-! At every intermediate depth, the remaining number of shells indexes
the period. The mark is controlled by the second coordinate of `major`;
the first coordinate bounds the accumulated scalar increments. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open Volume (Activities Local Carries Supported At reg regionAt down)
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6600
set_option Elab.async false
attribute [local irreducible] System.run Shell.covariance Shell.fluctuation meshPotential
  Volume.lifted FSp.clos JetMass forward seed transfer

variable {K : 𝓢(ℝ,ℝ)} (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (S : System) [NeZero S.L] (g m : ℝ)

def SeedBound :=
  ∀ k : ℕ, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    ∀ (D : Finset Blk) (ψ : Sm), twistedField a ψ → ∀ C : ℝ,
    (∀ X : Finset (Volume.Site a), reg (2*S.κ) X ψ ≤ C) →
    JetMass S.L (S.stage g k).h (2*S.κ) (seed hs S g m k ha D ψ) (C*price S.L D.card)

def StepBound (T A M : ℝ) :=
  ∀ k : ℕ, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a →
    ∀ {D j t}, IsPoly S.L 0 D → Atomic D j t → t ≤ M →
    ∀ p : PairData (a*S.L), Local p.2 → Supported p.2 → Carries p.2 D →
    ∀ d > (0:ℝ), JetMass S.L (S.stage g k).h (2*S.κ) p.2 d →
    let u := transfer hs S g m k ha D j p
    ‖u.1-p.1‖ ≤ d ∧ JetMass S.L (S.stage g (k+1)).h (2*S.κ) u.2
      (bill D T A (price S.L D.card) t d ‖p.1‖)

def GasIdentity :=
  ∀ k, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a → ∀ φ, twistedField a φ →
    (∫ ζ, gas hs S g m k (ha.mul S.odd) (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * gas hs S g m (k+1) ha φ

def ValueIdentity :=
  ∀ k, ∀ {a : ℕ} [NeZero a] (ha : Odd a), 29 ≤ a → ∀ φ, twistedField a φ →
    ∀ {D j M}, IsPoly S.L 0 D → Atomic D j M →
    ∀ p : PairData (a*S.L), Carries p.2 D → controlled (2*S.κ) p.2 →
    (∫ ζ, value hs S g m k (ha.mul S.odd) j p (down S.L S.ε φ+ζ) ∂shell hs S k ha) =
      vac S g m k a * value hs S g m (k+1) ha (j ∘ down S.L S.ε)
        (transfer hs S g m k ha D j p) φ

def FinalBound {q : ℕ} [NeZero q] (hq : Odd q) (M R : ℝ) :=
  ∀ k, ∀ b ≥ (0:ℝ), ∀ (p : PairData q), End.size (2*S.κ) b p.2 →
    ∀ t ∈ Icc (0:ℝ) M, ∀ {D j}, Atomic D j t → ∀ r,
    reads (End.law hs S.F (power S.ε) hq (S.odd.pow (n := k)))
      (gas hs S g m k hq) (value hs S g m k hq j p) r →
    ‖r - p.1‖ ≤ R * (b + ‖p.1‖ * t)

variable {S g m} {q : ℕ} [NeZero q] {hq : Odd q} {D : Finset Blk} {j : Sm → ℝ}
    {ψ : ℕ → Sm} {T A M b R : ℝ} {k N : ℕ}
    (hL : 65536 ≤ S.L) (he : S.ε ∈ Ioc (0:ℝ) (1/5)) (hsize : 29 ≤ q)
    (ht : 0 < T) (hA : 0 ≤ A) (hb : 0 < b) (hd : IsPoly S.L 0 D) (hj : Atomic D j M)
    (h₀ : JetMass S.L (S.stage g k).h (2*S.κ)
      (seed hs S g m k (side_odd hq S.odd N) D (ψ (side q S.L N))) b)
    (hp : StepBound hs S g m T A M)

include hL he hsize ht hA hb hd hj h₀ hp in
theorem march_estimate (i n : ℕ) (hi : i+n=N) :
    let p := march hs S g m k D j ψ i (side_odd hq S.odd n)
    let P := major S.L D T A M b
    Local p.2 ∧ Supported p.2 ∧ ‖p.1‖ ≤ (P i).1 ∧
    JetMass S.L (S.stage g (k+i)).h (2*S.κ) p.2 (P i).2 ∧
    (∀ l : ℕ, n = l+1 →
      ‖(march hs S g m k D j ψ (i+1) (side_odd hq S.odd l)).1 - p.1‖ ≤ (P i).2) := by
  let P := major S.L D T A M b
  have hl : 1 < S.L := by omega
  have hpos (i) : 0 ≤ (P i).1 ∧ 0 < (P i).2 := major_pos S.odd.pos ht hA hj.nonneg hb i
  have hstep (i n : ℕ) :
      let p := march hs S g m k D j ψ i (side_odd hq S.odd (n+1))
      let u := march hs S g m k D j ψ (i+1) (side_odd hq S.odd n)
      Local p.2 → Supported p.2 → ‖p.1‖ ≤ (P i).1 →
      JetMass S.L (S.stage g (k+i)).h (2*S.κ) p.2 (P i).2 →
      Local u.2 ∧ Supported u.2 ∧ ‖u.1‖ ≤ (P (i+1)).1 ∧
        JetMass S.L (S.stage g (k+(i+1))).h (2*S.κ) u.2 (P (i+1)).2 ∧
        ‖u.1-p.1‖ ≤ (P i).2 := by
    intro p u hlc hsupp hc hw
    have hi' := region_poly S.odd hd i
    have hj' := source_at hj S.odd hL he i
    have hcar := march_carries hs S g m k (side_odd hq S.odd (n+1)) D j ψ i
    have hq' := hsize.trans (side_big S.odd n)
    have hh := hp (k+i) (side_odd hq S.odd n) hq' hi' hj' (mass_le hj.nonneg i) p
      hlc hsupp hcar _ (hpos i).2 hw
    have hinc : ‖u.1-p.1‖ ≤ (P i).2 := by unfold u; rw [march]; exact hh.1
    refine ⟨?_,?_,?_,?_,hinc⟩
    · unfold u; rw [march]; exact transfer_local hs hlc hj'
    · unfold u; rw [march]; exact transfer_supported hs hl hsupp hi'
    · exact (norm_le_norm_sub_add u.1 p.1).trans
        ((add_le_add hinc hc).trans_eq (add_comm _ _))
    · unfold u; rw [march]
      exact enlarge hh.2 (bill_mono ht.le hA (price_pos S.odd.pos _).le hj'.nonneg
        (hpos i).2.le (norm_nonneg _) (price_le S.odd.pos (region_card _ _ _)) le_rfl hc)
  have aux (i n) (hn : i+n=N) :
      let p := march hs S g m k D j ψ i (side_odd hq S.odd n)
      Local p.2 ∧ Supported p.2 ∧ ‖p.1‖ ≤ (P i).1 ∧
      JetMass S.L (S.stage g (k+i)).h (2*S.κ) p.2 (P i).2 := by
    induction i generalizing n with
    | zero =>
      rw [zero_add] at hn
      subst n
      simp only [march,Nat.add_zero,norm_zero]
      exact ⟨seed_local hs (torus_local S g m k hs (side_odd hq S.odd N)) _ _,
        seed_supported hs hl hd _,le_rfl,h₀⟩
    | succ i ih =>
      obtain ⟨hu,hv,hc,hw⟩ := ih (n+1) (by omega)
      obtain ⟨hu',hv',hc',hw',_⟩ := hstep i n hu hv hc hw
      exact ⟨hu',hv',hc',hw'⟩
  obtain ⟨hu,hv,hc,hw⟩ := aux i n hi
  refine ⟨hu,hv,hc,hw,?_⟩
  rintro l rfl
  exact (hstep i l hu hv hc hw).2.2.2.2

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
