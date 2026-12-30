import ConformalQFT.TwistObserveLimit

/-! To test a bound on an arbitrary smooth field, cut off beyond the
specified blocks, then extend with the twist. Both the activity and
the regulator on these blocks keep their exact values. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Observe
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving Ordinary
open scoped SchwartzMap FourierTransform Real ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option Elab.async false

private lemma cut (X : Finset Blk) :
    ∃ D : Finset Blk, Volume.Level D ∧ ∀ φ : Sm, ∃ H : Sm, Volume.Confined D H ∧
      ∀ b ∈ X, ∀ y ∈ Flow.FC.cube b.pos, (H:E3 → ℝ) y = (φ:E3 → ℝ) y := by
  have hc : IsCompact (⋃ b ∈ X, Flow.FC.cube b.pos) :=
    X.finite_toSet.isCompact_biUnion (fun b _ => cube_compact b.pos)
  obtain ⟨R,hR⟩ := (hc.image DCutoff.euclid.continuous).isBounded.exists_norm_le
  let χ : ContDiffBump (0:R3) :=
    ⟨|R|+1,|R|+2,by positivity,by linarith⟩
  obtain ⟨D,hd,hD⟩ := Wrap.cover (R := |R|+1) (by decide : 1 < 3)
  refine ⟨D,hd.2,fun φ => ?_⟩
  let H : Sm := ⟨fun y => χ (DCutoff.euclid y) * (φ:E3 → ℝ) y,
    (χ.contDiff.comp DCutoff.euclid.contDiff).mul (sm φ)⟩
  refine ⟨H,?_,?_⟩
  · intro y hy
    apply hD (DCutoff.euclid y)
    by_contra! h
    have hz : χ (DCutoff.euclid y) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right]
      change |R|+2 ≤ _
      linarith)
    exact hy (mul_eq_zero_of_left hz _)
  intro b hb y hy
  have h := hR _ (mem_image_of_mem _ (mem_iUnion₂.mpr ⟨b,hb,hy⟩))
  have he : χ (DCutoff.euclid y) = 1 := χ.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (by change _ ≤ |R|+1; linarith [le_abs_self R]))
  exact (congrArg (· * (φ:E3 → ℝ) y) he).trans (one_mul _)

lemma test_fields {X : Finset Blk} (hx : Volume.Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ : Sm, ∃ ψ : Sm, twistedField a ψ ∧
      (∀ b ∈ X, ∀ y ∈ cb b, (ψ:E3 → ℝ) y = (φ:E3 → ℝ) y) ∧
      ∀ κ, Volume.reg κ (Volume.project a X) ψ =
        largeReg κ (restrictSmooth 6 (by decide) X φ) := by
  obtain ⟨D,hd,hD⟩ := cut X
  filter_upwards [signedWrap_local hd X,in_window hx hx] with a hw ha _ φ
  obtain ⟨H,hH,he⟩ := hD φ
  let ψ := signedWrap a hH.compact
  have hp := signedWrap_twisted a hH.compact
  have hψ (b) (hb : b ∈ X) (y) (hy : y ∈ cb b) : (ψ:E3 → ℝ) y = (φ:E3 → ℝ) y :=
    ((hw H hH).2.1 b hb y (cb_sub_cube hy)).trans (he b hb y (cb_sub_cube hy))
  refine ⟨ψ,hp,hψ,fun κ => ?_⟩
  obtain ⟨f,hf,he'⟩ := ha.chart
  rw [reg_twisted hp hf,he',largeReg_restrictSmooth,largeReg_restrictSmooth]
  exact Finset.prod_congr rfl fun b hb => Volume.G_congr b κ (hψ b hb)

theorem local_bound {X : Finset Blk} (hx : Volume.Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ {κ b : ℝ} {U : Volume.Activities a} {W : Ordinary.Mark},
      End.size κ b U → Same U W X → Reads W →
      ∀ φ, ‖W X φ‖ ≤ b * largeReg κ (restrictSmooth 6 (by decide) X φ) := by
  filter_upwards [test_fields hx] with a ha _ κ b U W hu he hw φ
  obtain ⟨ψ,hp,hψ,hreg⟩ := ha φ
  have h := hu.2 (Volume.project a X) ψ hp
  rwa [he ψ hp,hw.eq hx hψ,hreg] at h

end
end ConformalQFT.Lattice.Mesh.Quotient.Observe
