import ConformalQFT.TwistedWeights
import ConformalPhi4.Volume.ShiftCost

/-! Smooth signed periodization. The image sum is locally finite; its
vanishing on exterior closed cubes uses continuity across their faces. -/
namespace ConformalQFT.Lattice.Mesh
open MeasureTheory Set Filter Topology ConformalPhi4 Flow Flow.FC BMS Tiling
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1300000

private lemma signed_smooth (a : ℕ) [NeZero a] {H : Sm} (hc : Volume.CompactPath H) :
    ContDiff ℝ ∞ (fun x : E3 =>
      ∑' z : Site, (-1:ℝ)^(z 1) * (H:E3 → ℝ) (x + DCutoff.move a z)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S,hS⟩ := DCutoff.finite_images (show (0:ℝ) < a by exact_mod_cast NeZero.pos a) hc x
  have ht : ContDiff ℝ ∞ (fun y : E3 =>
      ∑ z ∈ S, (-1:ℝ)^(z 1) * (H:E3 → ℝ) (y + DCutoff.move a z)) :=
    ContDiff.sum fun _ _ => contDiff_const.mul ((sm H).comp (contDiff_id.add contDiff_const))
  refine ht.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  exact tsum_eq_sum fun z hz => mul_eq_zero_of_right _ (hS z hz y hy)

def signedWrap (a : ℕ) [NeZero a] {H : Sm} (hc : Volume.CompactPath H) : Sm :=
  ⟨_,signed_smooth a hc⟩

lemma signedWrap_eval (a : ℕ) [NeZero a] {H : Sm} (hc : Volume.CompactPath H) (x : E3) :
    (signedWrap a hc : E3 → ℝ) x =
      ∑' z : Site, (-1:ℝ)^(z 1) * (H:E3 → ℝ) (x + DCutoff.move a z) := rfl

lemma signedWrap_twisted (a : ℕ) [NeZero a] {H : Sm} (hc : Volume.CompactPath H) :
    twistedField a (signedWrap a hc) := by
  intro x w
  change (signedWrap a hc : E3 → ℝ) (x.ofLp + DCutoff.move a w) =
    (-1:ℝ)^(w 1) * (signedWrap a hc : E3 → ℝ) x.ofLp
  rw [signedWrap_eval,signedWrap_eval,← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addLeft w).tsum_eq]
  refine tsum_congr fun z => ?_
  have hw : (-1:ℝ)^(w 1) * (-1:ℝ)^(w 1) = 1 := by
    rw [← mul_zpow]; simp
  simp only [Equiv.coe_addLeft,Pi.add_apply,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),
    DCutoff.move_add,add_assoc,← mul_assoc,hw,one_mul]

lemma signedWrap_zero {a : ℕ} [NeZero a] {D : Finset Blk} {H : Sm}
    (h : Volume.Confined D H) {b : Site} (hb : Volume.reduce a b ∉ Volume.project a D)
    {y : E3} (hy : y ∈ Flow.FC.cube b) :
    (signedWrap a h.compact : E3 → ℝ) y = 0 := by
  rw [signedWrap_eval]
  refine (tsum_congr (g := fun _ => (0:ℝ)) fun z => ?_).trans tsum_zero
  have he : Volume.reduce a (b + Volume.stretch a z) = Volume.reduce a b := by
    funext i
    change ((b i + z i * (a:ℤ) : ℤ) : ZMod a) = (b i:ZMod a)
    simp
  have hn (l) (hl : l ∈ D) : b + Volume.stretch a z ≠ l.pos :=
    fun hh => hb (by rw [← he,hh]; exact Volume.residue_mem_project a hl)
  have ht : y + DCutoff.move a z ∈ Flow.FC.cube (b + Volume.stretch a z) := by
    refine mem_cube.mpr fun i => ?_
    change |y i + (a:ℝ) * (z i:ℝ) - ((b i + z i * (a:ℤ) : ℤ):ℝ)| ≤ _
    push_cast
    convert mem_cube.mp hy i using 2
    ring
  exact mul_eq_zero_of_right _ (h.vanish hn ht)

lemma signedWrap_off {a : ℕ} [NeZero a] {D : Finset Blk} {H : Sm}
    (h : Volume.Confined D H) {s : Finset (Volume.Site a)}
    (hs : Disjoint (Volume.project a D) s) (φ : Sm) :
    Volume.observe (Volume.region 1 s) (φ + signedWrap a h.compact) =
      Volume.observe (Volume.region 1 s) φ := by
  funext x
  obtain ⟨b,hb,hh⟩ := x.property
  have hy : x.val.ofLp ∈ Flow.FC.cube b := mem_cube.mpr fun i => by
    simpa only [Nat.cast_one,one_mul] using hh i
  change (φ:E3 → ℝ) x.val.ofLp + (signedWrap a h.compact:E3 → ℝ) x.val.ofLp = _
  rw [signedWrap_zero h (Finset.disjoint_left.mp hs.symm hb) hy,add_zero]
  rfl

end
end ConformalQFT.Lattice.Mesh
