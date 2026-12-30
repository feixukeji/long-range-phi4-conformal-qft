import ConformalQFT.TwistAgreeTransfer

/-!
# Fixed marked steps on the twisted quotient (§4.6)

`readable` gives measurability with respect to the restrictions on the
prescribed blocks. `agreement` identifies both the running scalar and
the marked activity with the ordinary-lattice recursion. The finite
family of predecessor sets is chosen before the orbit, source, shift
and starting depth.
-/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
open scoped SchwartzMap Real FourierTransform
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] System.run meshPotential Shell.covariance Shell.fluctuation
  Volume.lifted BMS.finiteStep Volume.Slice.output initial applyMark forward seed transfer update

theorem agreement {K F : 𝓢(ℝ,ℝ)} {B : 𝓢(Shell.R4,ℝ)}
    (hs : ∀ t : ℝ, 11 ≤ |t| → K t = 0)
    (hB : ∀ x, 1/256 ≤ ‖x‖ → B x = 0)
    (hF : ∀ p : Shell.R4, 𝓕 (toC B) ((2*π)⁻¹ • p) = (F ‖p‖ : ℂ))
    (hn : (∫ t in Ioi (0:ℝ), t * F t ^ 2) = 1)
    {L : ℕ} (ho : Odd L) (hl : 43 ≤ L) (D : Finset Blk) (hd : IsPoly L 0 D)
    (i : ℕ) (X : Finset Blk) (hx : ∀ x ∈ X, x.lev = 0) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a] (ha : Odd a),
    ∀ {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/5)) (κ c : ℝ),
    let S := actual hs hn ho he κ c
    let _ : NeZero S.L := ⟨S.odd.pos.ne'⟩
    ∀ g m, S.Tuned g m → ∀ k : ℕ, ∀ {j : Sm → ℝ} {M : ℝ}, Atomic D j M →
    ∀ (H : Sm) (hH : Volume.Confined D H),
    let P := march hs S g m k D j (wrapped hH) i ha
    let Q := meshRun S g m k D j H i
    P.1 = Q.1 ∧ ∀ φ, twistedField a φ → P.2 (Volume.project a X) φ = Q.2 X φ := by
  induction i generalizing X with
  | zero =>
    filter_upwards [eventually_ge_atTop 29,in_window (D := D) (X := X) hd.2 hx,
      signedWrap_local hd.2 X] with a ha' hw ht
    intro _ ha ε he κ c S inst g m h k j M hj H hH P Q
    suffices Same (seed hs S g m k ha D (wrapped hH a)) (initial S.L (layer S g m k) D H) X by
      simpa only [P,Q,march,meshRun,run,Nat.add_zero,true_and,Same] using this
    rw [wrapped_eq]
    intro φ hp
    exact (seed_eq hs hB hF hn ho hl ha ha' he hd hw k
      (signedWrap_twisted a hH.compact) hp h).trans
        (read_translation h k hx (ht H hH).2.1 φ)
  | succ i ih =>
    let B' := Volume.regionAt L D i
    have hB' : IsPoly L 0 B' := region_poly ho hd i
    have ht : Tendsto (fun a => a*L) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n ho.pos) tendsto_id
    have hprev := (eventually_all_finset (needed L X)).mpr
      (fun Y hy => ht.eventually (ih Y (needed_level ho hy)))
    filter_upwards [eventually_ge_atTop 29,room (X := X) ho hB'.2 hx,hprev] with a ha' hr hu
    intro _ ha ε he κ c S inst g m h k j M hj H hH P Q
    let _ : NeZero L := ⟨ho.pos.ne'⟩
    let p : PairData (a*L) := march hs S g m k D j (wrapped hH) i (ha.mul S.odd)
    let q := meshRun S g m k D j H i
    have hL : 1 < S.L := by change 1 < L; omega
    have hc : Volume.Carries p.2 B' :=
      march_carries hs S g m k (ha.mul S.odd) D j (wrapped hH) i
    have hv : Volume.Supported p.2 :=
      march_support hs S g m k hL hd j (wrapped hH) i (ha.mul S.odd)
    have hw : Reads q.2 := readable hs hn ho he κ c D hd i hj H g m h k
    have heq : ∀ Y ∈ needed L X, p.1 = q.1 ∧ Same p.2 q.2 Y :=
      fun Y hy => hu Y hy (ha.mul ho) he κ c g m h k hj H hH
    have e := transfer_eq hs hB hF hn ho hl ha ha' he (k+i) hB' hr
      (hj.iterate ho ε i) p q hc hv hw heq h
    dsimp only [P,Q,meshRun]
    rw [march,run]
    exact e

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
