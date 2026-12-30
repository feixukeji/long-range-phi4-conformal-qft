import ConformalQFT.BridgePath
import ConformalQFT.TwistObserveGrowth

/-! Uniform periodization on a fixed support, and extension of the
mass estimate to arbitrary smooth test fields by a local cutoff. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Set ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Volume (Level project reg)
open DCutoff (periodicSet)
open Mesh.Quotient.Ordinary (Reads in_window)
open private Mesh.Quotient.Observe.cut from ConformalQFT.TwistObserveGrowth
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800

namespace Agree

def Same {a : ℕ} (U : Volume.Activities a) (W : Mesh.Quotient.Ordinary.Mark)
    (X : Finset Blk) : Prop :=
  ∀ φ ∈ periodicSet a, U (project a X) φ = W X φ

lemma wrap_eq {B : Finset Blk} {H : Sm} (hH : Volume.Confined B H) (a : ℕ) [NeZero a] :
    wrapped hH a = Volume.wrap a hH.compact := by rw [wrapped,dif_pos (NeZero.ne a)]

lemma wrap_on (B X : Finset Blk) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ H : Sm, ∀ hH : Volume.Confined B H,
      ∀ b ∈ X, ∀ y ∈ cb b, (wrapped hH a : E3 → ℝ) y = (H:E3 → ℝ) y := by
  have hc : IsCompact (⋃ b ∈ B ∪ X, Flow.FC.cube b.pos) :=
    (B ∪ X).finite_toSet.isCompact_biUnion (fun b _ => cube_compact b.pos)
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*R))]
    with a ha _ H hH b hb y hy
  have hy' := hR y (mem_iUnion₂.mpr ⟨b,Finset.mem_union_right _ hb,cb_sub_cube hy⟩)
  rw [wrap_eq]
  change (∑' z : DCutoff.Grid, (H:E3 → ℝ) (y+DCutoff.move a z)) = _
  rw [tsum_eq_single (0:DCutoff.Grid)]
  · have h0 : DCutoff.move a 0 = 0 := by
      ext i
      change (a:ℝ)*((0:DCutoff.Grid) i:ℝ) = 0
      simp
    rw [h0,add_zero]
  intro z hz
  by_contra hn
  obtain ⟨b',hb',h⟩ := hH _ hn
  have hu := hR _ (mem_iUnion₂.mpr ⟨b',Finset.mem_union_left _ hb',h⟩)
  have hm := norm_sub_le (y + DCutoff.move a z) y
  rw [add_sub_cancel_left] at hm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have ht : |(a:ℝ)*(z i:ℝ)| ≤ ‖DCutoff.move a z‖ := norm_le_pi_norm (DCutoff.move a z) i
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  have h₁ : 1 ≤ |(z i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg a) h₁]

lemma fields {X : Finset Blk} (hx : Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a], ∀ φ : Sm, ∃ ψ ∈ periodicSet a,
      (∀ b ∈ X, ∀ y ∈ cb b, (ψ:E3 → ℝ) y = (φ:E3 → ℝ) y) ∧
      ∀ κ, reg κ (project a X) ψ = largeReg κ (restrictSmooth 6 (by decide) X φ) := by
  obtain ⟨B,_,hB⟩ := Mesh.Quotient.Observe.cut X
  filter_upwards [wrap_on B X,in_window hx hx] with a hw ha _ φ
  obtain ⟨H,hH,he⟩ := hB φ
  have hp : wrapped hH a ∈ periodicSet a := by rw [wrap_eq]; exact Volume.wrap_periodic _
  have hψ (b) (hb : b ∈ X) (y) (hy : y ∈ cb b) : (wrapped hH a:E3 → ℝ) y = (φ:E3 → ℝ) y :=
    (hw H hH b hb y hy).trans (he b hb y (cb_sub_cube hy))
  refine ⟨_,hp,hψ,fun κ => ?_⟩
  obtain ⟨f,hf,he'⟩ := ha.chart
  rw [Volume.reg_lift hp hf,he',largeReg_restrictSmooth,largeReg_restrictSmooth]
  exact Finset.prod_congr rfl fun b hb => Volume.G_congr b κ (hψ b hb)

end Agree

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
    (A : D.Dynamics P ε)

theorem local_bound {X : Finset Blk} (hx : Volume.Level X) :
    ∀ᶠ a : ℕ in atTop, ∀ [NeZero a] {κ b : ℝ} {U : Volume.Activities a}
      {W : Mesh.Quotient.Ordinary.Mark}, Mass A κ U b →
    (∀ φ ∈ DCutoff.periodicSet a, U (Volume.project a X) φ = W X φ) →
    Mesh.Quotient.Ordinary.Reads W →
    ∀ φ, ‖W X φ‖ ≤ b * largeReg κ (restrictSmooth 6 (by decide) X φ) := by
  filter_upwards [Agree.fields hx] with a ha _ κ b U W hu he hw φ
  obtain ⟨w,hn,ht,hjet⟩ := hu
  have hsum (Y : Finset (Volume.Site a)) : w Y ≤ b := by
    refine le_trans ?_ ht
    exact (le_mul_of_one_le_left (hn Y) (one_le_pow₀ (one_le_pow₀ P.L1.le))).trans
      (Finset.single_le_sum (f := fun T => ((P.L:ℝ)^5)^T.card * w T)
        (fun T _ => mul_nonneg (by positivity) (hn T)) (Finset.mem_univ Y))
  obtain ⟨ψ,hp,hψ,hreg⟩ := ha φ
  have h := (hjet (project a X) ψ hp 0 (Volume.Direction.zero (Volume.h_pos A).le _)).2
  have h' : ‖U (project a X) ψ‖ ≤ b * reg κ (project a X) ψ := by
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (hsum _) (Volume.reg_pos ..).le))
    simpa only [Volume.along,zero_smul,add_zero] using
      JetN.norm_le_Jn 9 (Volume.along (U (project a X)) ψ 0) 0
  rwa [he ψ hp,hw.eq hx hψ,hreg] at h'

end
end ConformalQFT.Lattice.Bridge
