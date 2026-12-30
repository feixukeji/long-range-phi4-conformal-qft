import ConformalQFT.TwistWrapField

/-! A single lower bound on the period works for all paths confined to
the same blocks, all regulator parameters and all torus subregions. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
noncomputable section
set_option maxHeartbeats 1500000

variable {D : Finset Blk} {H : Sm} {a : ℕ} [NeZero a]

private lemma agree_half (h : Volume.Confined D H)
    (hD : ∀ b ∈ D, ∀ y ∈ Flow.FC.cube b.pos, ‖y‖ < (a:ℝ)/2)
    (x : E3) (hx : ‖x‖ ≤ (a:ℝ)/2) :
    (signedWrap a h.compact : E3 → ℝ) x = (H:E3 → ℝ) x := by
  rw [signedWrap_eval,tsum_eq_single (0 : Site)]
  · have h0 : DCutoff.move a 0 = 0 := by
      ext i
      change (a:ℝ) * ((0:Site) i:ℝ) = 0
      simp
    simp [h0]
  intro z hz
  refine mul_eq_zero_of_right _ ?_
  by_contra hn
  obtain ⟨b,hb,hy⟩ := h _ hn
  have hm := hD b hb _ hy
  have hu := norm_sub_le (x + DCutoff.move a z) x
  rw [add_sub_cancel_left] at hu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have ht : |(a:ℝ)*(z i:ℝ)| ≤ ‖DCutoff.move a z‖ := norm_le_pi_norm (DCutoff.move a z) i
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  have h₁ : 1 ≤ |(z i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg a) h₁]

private lemma signed_cost {r : ℕ} (ha : 2*r+2 ≤ a) (hr : D ⊆ Volume.window r)
    (h : Volume.Confined D H) (he : ∀ b ∈ D, ∀ y ∈ Flow.FC.cube b.pos,
      (signedWrap a h.compact : E3 → ℝ) y = (H:E3 → ℝ) y)
    {κ : ℝ} (hκ : 0 ≤ κ) (Y : Finset (Volume.Site a)) :
    Volume.reg κ Y (signedWrap a h.compact) ≤ largeReg κ (restrictSmooth 6 (by decide) D H) := by
  have hm : ∀ i ∉ Volume.project a D, Volume.siteG κ (signedWrap a h.compact) i = 1 := by
    intro i hi
    have hz : ∀ y ∈ cb (Volume.block 0 (Volume.rep i)),
        (signedWrap a h.compact:E3 → ℝ) y = ((0:Sm):E3 → ℝ) y :=
      fun _ hy => signedWrap_zero h (by
        change Volume.reduce a (Volume.rep i) ∉ _
        rwa [Volume.reduce_rep]) (cb_sub_cube hy)
    unfold Volume.siteG
    rw [Volume.G_congr _ _ hz]
    simpa only [Volume.reg,Finset.prod_singleton,Volume.siteG] using Volume.reg_zero {i} κ
  have hfull : Volume.reg κ (Finset.univ : Finset (Volume.Site a)) (signedWrap a h.compact) =
      Volume.reg κ (Volume.project a D) (signedWrap a h.compact) :=
    (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => hm i hi).symm
  refine (Volume.reg_mono hκ (Finset.subset_univ _) _).trans_eq (hfull.trans ?_)
  rw [Quotient.reg_twisted (signedWrap_twisted _ _)
    ((Volume.chart_lift ha).mono (Volume.chart_contains a hr)),Volume.chart_section ha hr,
    largeReg_restrictSmooth,largeReg_restrictSmooth]
  exact Finset.prod_congr rfl fun b hb =>
    Volume.G_congr b κ fun y hy => he b hb y (cb_sub_cube hy)

omit [NeZero a] in
theorem signedWrap_local {D : Finset Blk} (hd : ∀ b ∈ D, b.lev = 0) (X : Finset Blk) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ (H : Sm) (h : Volume.Confined D H),
      (∀ x : R3, (∀ i, |x i| ≤ (a:ℝ)/2) →
        DCutoff.eval (signedWrap a h.compact) x = DCutoff.eval H x) ∧
      (∀ b ∈ X, ∀ y ∈ Flow.FC.cube b.pos, (signedWrap a h.compact : E3 → ℝ) y = (H:E3 → ℝ) y) ∧
      ∀ κ ≥ (0:ℝ), ∀ Y : Finset (Volume.Site a),
        Volume.reg κ Y (signedWrap a h.compact) ≤ largeReg κ (restrictSmooth 6 (by decide) D H) := by
  classical
  obtain ⟨r,hr⟩ := (Volume.window_eventually hd).exists
  have hc : IsCompact (⋃ b ∈ D ∪ X, Flow.FC.cube b.pos) :=
    (D ∪ X).finite_toSet.isCompact_biUnion (fun b _ => cube_compact b.pos)
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (2*r+2),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*R))] with a ha hR' _ H h
  have hu (b) (hb : b ∈ D ∪ X) (y) (hy : y ∈ Flow.FC.cube b.pos) : ‖y‖ < (a:ℝ)/2 := by
    have ht := hR y (Set.mem_iUnion₂.mpr ⟨b,hb,hy⟩)
    linarith
  have hh := agree_half (a := a) h (fun b hb => hu b (Finset.mem_union_left _ hb))
  refine ⟨fun x hx => hh x.ofLp ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hx),
    fun b hb y hy => hh y (hu b (Finset.mem_union_right _ hb) y hy).le,fun _ hκ => ?_⟩
  exact signed_cost ha hr h (fun b hb y hy =>
    hh y (hu b (Finset.mem_union_left _ hb) y hy).le) hκ

end
end ConformalQFT.Lattice.Mesh
