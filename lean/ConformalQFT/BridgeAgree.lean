import ConformalQFT.BridgeAgreeTransfer

/-!
# Local agreement of the two continuous recursions (§4.6)

For fixed depth and test blocks, choose the period threshold before
the path and the confined translation. Only the subsets of the children
and the small supports of the scalar charge are needed one layer earlier.
`readable` and `local_bound` give the corresponding local measurability
and growth estimates on the ordinary lattice.
-/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh.Quotient.Ordinary (in_window needed needed_level region_poly)
open FluctuationLaw (smearSource)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option Elab.async false
attribute [local irreducible] Volume.lifted BMS.finiteStep Volume.Slice.output
  update forward seed transfer Mesh.Quotient.Ordinary.update

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε) [NeZero P.L] {B : Finset Blk} {f : Test}

theorem agreement (hv : Available P ε) (hd : IsPoly P.L 0 B) (hf : HasCompactSupport f)
    (hl : ∀ x ∈ tsupport f, Mesh.Quotient.Located B x) (i : ℕ)
    (X : Finset Blk) (hx : Volume.Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a] (J : ℕ → A.S.rg.Shell) (x : ℕ → A.S.rg.Point)
    (K : ℕ → Family), Path A J x K i →
    ∀ (H : Sm) (hH : Volume.Confined B H),
    let p := march A J x K B (FluctuationLaw.smearSource (f ∘ DCutoff.euclid)) (wrapped hH) i a
    let q := plain A J x B f H i
    p.1 = q.1 ∧ ∀ φ ∈ DCutoff.periodicSet a, p.2 (Volume.project a X) φ = q.2 X φ := by
  induction i generalizing X with
  | zero =>
    filter_upwards [eventually_ge_atTop 29,in_window (D := B) (X := X) hd.2 hx,
      Agree.wrap_on B X] with a ha hw ht
    intro _ J x K h H hH
    obtain ⟨hk,he⟩ := (h.1 0 le_rfl).2 a ha
    dsimp only [plain]
    rw [march,Mesh.Quotient.Ordinary.run]
    exact ⟨rfl,Agree.seed_wrapped A (J 0) (x 0) hd hx hw (Agree.adm A h) hk.2.1 he hH (ht H hH)⟩
  | succ i ih =>
    have hb := region_poly P.odd hd i
    have ht : Tendsto (fun a => a*P.L) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n P.odd.pos) tendsto_id
    have hprev := (eventually_all_finset (needed P.L X)).mpr
      (fun Y hy => ht.eventually (ih Y (needed_level P.odd hy)))
    filter_upwards [eventually_ge_atTop 29,Mesh.Quotient.Ordinary.room (X := X) P.odd hb.2 hx,
      hprev] with a ha hr hu
    intro _ J x K h H hH
    have h' := Agree.prev A h
    let j := smearSource (f ∘ DCutoff.euclid)
    let p := march A J x K B j (wrapped hH) i (a*P.L)
    let q := plain A J x B f H i
    have hp := Agree.march_placed A hd j (wrapped hH) h'
      (ha.trans (Nat.le_mul_of_pos_right a P.odd.pos))
    have hw := readable A J x K hd hf hl H i h'
    have heq : ∀ Y ∈ needed P.L X, p.1 = q.1 ∧ Agree.Same p.2 q.2 Y :=
      fun Y hy => hu Y hy J x K h' H hH
    obtain ⟨k,hk,he⟩ := Agree.density P.odd ε (Agree.located hf hl) i
    dsimp only [plain]
    rw [march,Mesh.Quotient.Ordinary.run,he]
    exact Agree.transfer_eq A hv ha h hb hr hk p q hp hw heq

end
end ConformalQFT.Lattice.Bridge
