import ConformalPhi4.WardEndLayer
import ConformalPhi4.WardPairEstimate

/-! Absolute sums for arbitrary anchored marks at the terminal scale.
Spare powers of two control the displacement from the anchor. -/
open MeasureTheory Finset Filter Topology
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics
noncomputable section
open BMS Tiling Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {y : Blk} {k : ℕ}
open FSp BMS.Reality BMS.Projection
open scoped ComplexConjugate
namespace EndPoint
open Volume Polymer Cluster Ins
variable {X Y Z : Finset Blk} {x : Blk} {d : ℝ}


def Level (X : Finset Blk) := ∀ x ∈ X, x.lev = 0

lemma blocks_level (r : ℕ) : Level (blocks r) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  rfl

lemma exhaustion (h : Level X) : ∀ᶠ r in atTop, X ⊆ blocks r := by
  refine (eventually_all_finset X).mpr fun x hx => ?_
  have hx' : ∀ᶠ r : ℕ in atTop, ∀ i, |x.pos i - (0 : Fin 3 → ℤ) i| ≤ (r:ℤ) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (x.pos i).natAbs] with r hr
    simp only [Pi.zero_apply,sub_zero]
    rw [← Int.natCast_natAbs]; exact_mod_cast hr
  filter_upwards [hx'] with r hr
  exact mem_image.mpr ⟨_,mem_box.mpr hr,Blk.ext (h x hx).symm rfl⟩

def weightAt (a : ℝ) (v : A.V y) (X : Finset Blk) : ℝ := a^X.card * ‖v.val X 0‖

lemma anchored_zero (v : A.V y) (h : v.val X 0 ≠ 0) :
    IsPoly P.L 0 X ∧ y ∈ X :=
  ⟨Classical.byContradiction fun hx => h ((Anchored.spec v).support X hx 0),
   Classical.byContradiction fun hx => h ((Anchored.spec v).anchor X hx 0)⟩

lemma weight_nn {a : ℝ} (ha : 0 ≤ a) (v : A.V y) (X) : 0 ≤ weightAt a v X :=
  mul_nonneg (pow_nonneg ha _) (norm_nonneg _)

lemma weight_sum (hy : y.lev = 0) (v : A.V y) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ (P.L:ℝ)^5) :
    Summable (weightAt a v) ∧ (∑' X, weightAt a v X) ≤ Anchored.starNorm v := by
  let b (X) := ‖v.val X 0‖
  have hf : polymerNorm P.L 0 0 (fun X => ENNReal.ofReal |b X|) ≤
      ENNReal.ofReal (Anchored.starNorm v) := by
    rw [Anchored.star_eq,globalZeroNorm]
    exact polymerNorm_mono_poly fun X _ => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact value_le_zero _ _
  have hz (X) (hx : ¬ Conn (Tch P.L) X) : b X = 0 := by
    unfold b; rw [(Anchored.spec v).support X (fun h => hx h.1) _,norm_zero]
  have h (s : Finset (Finset Blk)) : ∑ X ∈ s, weightAt a v X ≤ Anchored.starNorm v := by
    let Λ := insert y ((s.biUnion id).filter fun x => x.lev = 0)
    have hΛ : Level Λ := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hy
      · exact (mem_filter.mp hz).2
    have hs := finite_pinned (apply_nonneg _ _) hf hΛ hz (mem_insert_self y _)
    rw [← sum_filter_of_ne (p := fun X => v.val X 0 ≠ 0)
      (by intro X _ h0 h'; exact h0 (by simp [weightAt,h']))]
    refine le_trans ?_ hs
    refine le_trans (sum_le_sum (g := fun X => ((P.L:ℝ)^5)^X.card * |b X|)
      (fun X _ => ?_)) (sum_le_sum_of_subset_of_nonneg ?_ (fun X _ _ => by positivity))
    · unfold b weightAt
      rw [abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha ha' _) (norm_nonneg _)
    intro X hX
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    obtain ⟨hp,hm⟩ := anchored_zero v h₂
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hm⟩
    exact fun x hx => mem_insert_of_mem (mem_filter.mpr ⟨mem_biUnion.mpr ⟨X,h₁,hx⟩,hp.2 x hx⟩)
  exact ⟨summable_of_sum_le (weight_nn ha v) h,
    Real.tsum_le_of_sum_le (weight_nn ha v) h⟩

lemma eight (P : Plan N) : 8 ≤ (P.L:ℝ)^5 :=
  (by norm_num : (8:ℝ) ≤ 65536^5).trans (pow_le_pow_left₀ (by norm_num) P.large _)

end EndPoint
end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics
