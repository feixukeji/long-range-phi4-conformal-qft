import ConformalPhi4.WardMassGrid
import ConformalPhi4.WardMassNear

/-! Sum the one-step predictions and control the remaining grid tail. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate SchwartzMap
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical FSp BMS.Reality BMS.Projection EndPoint BMS.Wick Volume
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε : ℝ}
  {A : D.Dynamics P ε} {g m C B : ℝ} {X : Finset Blk} {U : PairPlan P}
  (F : Dynamics.Frame A g m C B)
open Initial MobileSource Dichotomy
variable {F} (G : Context F U) (floor : MobileFloor A g m) (lin : LinearRead A g m)
  {f : Initial.Test} (b : TestBox f)

open ConformalPhi4.Lattice
variable {l r : ℕ}

lemma cellSquare_eq (A : D.Dynamics P ε) (f : Initial.Test) (n : ℕ) (z : Grid) :
    cellSquare A f n (gridPoint z) =
      ∫ y in cb ⟨0,z⟩, probeMean A f n (euclid y)^2 := by
  rw [cellSquare,← integral_indicator (cb_meas _),← integral_indicator (cb_meas _)]
  let t : E3 := fun i => (z i : ℝ)
  conv_rhs => rw [← integral_add_right_eq_self _ t]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he : y+t ∈ cb ⟨0,z⟩ ↔ y ∈ cb Δ₀ := by
    simp only [cb,Set.mem_ofPred_eq,Pi.add_apply,t,Δ₀,Pi.zero_apply,Int.cast_zero]
    exact forall_congr' fun i => and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith)
  simp only [Set.indicator,he,map_add,gridPoint,t]

lemma cell_cover (A : D.Dynamics P ε) (h : b.R + P.L + 1 ≤ (l:ℝ)) (n : ℕ)
    {t : Finset Grid} (ht : box 0 l ⊆ t) :
    (∑ z ∈ t, cellSquare A f n (gridPoint z)) = ∫ x, probeMean A f n x^2 := by
  let u := fun z : Grid => (⟨0,z⟩ : Blk)
  let V := ⋃ z ∈ t, cb (u z)
  let w := fun y => probeMean A f n (euclid y)^2
  have hd : (t : Set Grid).PairwiseDisjoint (fun z => cb (u z)) := by
    intro a ha b hb hn
    exact FSp.cb_disj (S := {u a,u b}) (i := 0)
      (by simp [u]) (show u a ∈ ({u a,u b} : Finset Blk) by simp) (show u b ∈ ({u a,u b} : Finset Blk) by simp) (fun e => hn (congrArg Blk.pos e))
  have hi (z : Grid) (_ : z ∈ t) : IntegrableOn w (cb (u z)) :=
    ct_cb (((probe_cont A f n).comp euclid.continuous).pow 2) _
  have he : V.indicator w = w := by
    funext y
    by_cases hy : y ∈ V
    · exact Set.indicator_of_mem hy _
    rw [Set.indicator_of_notMem hy]
    have hR : b.R + P.L ≤ ‖euclid y‖ := by
      by_contra! hR
      apply hy
      refine Set.mem_biUnion (ht (x := Volume.nearest (euclid y)) (mem_box.mpr fun i => ?_)) ?_
      · rw [Pi.zero_apply,sub_zero]
        have h₀ : |euclid y i| ≤ ‖euclid y‖ := PiLp.norm_apply_le (euclid y) i
        have h₁ := abs_le.mp (Volume.nearest_bound (euclid y) i)
        exact_mod_cast (show |(Volume.nearest (euclid y) i : ℝ)| ≤ (l:ℝ) from
          abs_le.mpr ⟨by linarith [(abs_le.mp h₀).1],by linarith [(abs_le.mp h₀).2]⟩)
      · intro i
        change (↑⌊y i + 1/2⌋ : ℝ) - 1/2 ≤ y i ∧ y i < (↑⌊y i + 1/2⌋ : ℝ) + 1/2
        constructor
        · linarith [Int.floor_le (y i+1/2)]
        linarith [Int.lt_floor_add_one (y i+1/2)]
    simp only [w,probe_support A b.bounded.1 n hR,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow]
  calc
    _ = ∑ z ∈ t, ∫ y in cb (u z), w y := sum_congr rfl fun z _ => cellSquare_eq A f n z
    _ = ∫ y in V, w y := (integral_biUnion_finset t (fun z _ => cb_meas (u z)) hd hi).symm
    _ = ∫ y, w y := by rw [← integral_indicator (t.measurableSet_biUnion (fun _ _ => cb_meas _)),he]
    _ = _ := (int_R3 w).symm

def gridEnvelope (D : DCutoff) (U : PairPlan P) (C : ℝ) {f : Initial.Test}
    (b : TestBox f) (z : Grid) :=
  gridPrice D U C b * readPrice P .square * Abstract.reach P.L ‖gridPoint z‖ 0

structure GridWindow (D : DCutoff) (U : PairPlan P) (C : ℝ) {f : Initial.Test}
    (b : TestBox f) (a : ℝ) where
  t : Finset Grid
  l : ℕ
  r : ℕ
  cover : b.R + P.L + 1 ≤ (l:ℝ)
  large : box 0 l ⊆ t
  source : b.R+2 ≤ (r:ℝ)
  center : ∀ z ∈ t, Δ₀ ∈ boxAt (-(gridPoint z)) r
  tail : (∑' z : ↥(t : Set Grid)ᶜ, gridEnvelope D U C b z) ≤ a/8

variable {a : ℝ}

theorem grid_window (D : DCutoff) (U : PairPlan P) (C : ℝ) (b : TestBox f) (ha : 0 < a) :
    Nonempty (GridWindow D U C b a) := by
  obtain ⟨l,hl⟩ := exists_nat_ge (b.R + P.L + 1)
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (box 0 l)).and
    ((tendsto_tsum_compl_atTop_zero (gridEnvelope D U C b)).eventually_le_const
      (by positivity : 0 < a/8))).exists
  obtain ⟨s,hs⟩ := (t.finite_toSet.image (fun z => ‖gridPoint z‖)).bddAbove
  obtain ⟨r,hr⟩ := exists_nat_ge (max (b.R+2) (s+1))
  exact ⟨⟨t,l,r,hl,ht,(le_max_left _ _).trans hr,fun z hz =>
    box_center ((le_max_right _ _).trans hr) (hs (Set.mem_image_of_mem _ hz)),ht'⟩⟩

variable (w : GridWindow D U C b a)
def GridWindow.cost (w : GridWindow D U C b a) :=
  (w.t.card:ℝ) * |nearPrice D U b.R b.M (mass (f ∘ euclid)) w.r|

variable (hS : CleanRadius P U.src.CL U.src.cL U.src.er U.src.stepRatio ε) (law : ProbeLaw A g m)

include hS law in
theorem Context.grid_gaussian (n : ℕ) :
    |G.gridRead floor lin b n (F.cellVector n .square) - ∫ x, probeMean A f n x^2| ≤
      w.cost * ε^(1/2:ℝ) + a/8 := by
  let v := F.cellVector n .square
  let Z := fun z => atSourcePoint A g m lin n 1 f b (gridPoint z) v
  have hs : Summable Z := G.grid_summable floor lin b n v
  have henv : Summable (gridEnvelope D U C b) := (grid_reach P 0).mul_left _
  have hdom (z : Grid) : ‖Z z‖ ≤ gridEnvelope D U C b z :=
    (G.grid_bound floor lin b n v z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (F.cell_bound _ _) (gridPrice_pos D U G.cp b).le)
      (by unfold Abstract.reach; positivity))
  have tail : |∑' z : ↥(w.t : Set Grid)ᶜ, Z z| ≤ a/8 := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (hs.norm.subtype _)).trans
      (((hs.norm.subtype _).tsum_le_tsum (fun z : ↥(w.t : Set Grid)ᶜ => hdom z) (henv.subtype _)).trans w.tail)
  change |(∑' z, Z z) - _| ≤ _
  rw [← hs.sum_add_tsum_subtype_compl w.t,add_sub_right_comm,
    ← cell_cover b A w.cover n w.large,← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ tail)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => |nearPrice D U b.R b.M (mass (f ∘ euclid)) w.r| * ε^(1/2:ℝ)) fun z hz => ?_).trans_eq ?_)
  · change |reading A g m n 1 b.r _ _ v - _| ≤
      |nearPrice D U b.R b.M (mass (f ∘ euclid)) w.r| * ε^(1/2:ℝ)
    rw [law.independent b.bounded b.radius w.source n v (gridPoint z)]
    exact (G.cell_near w.source hS le_rfl floor b.bounded n _ (w.center z hz)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg A.S.small.range.1.le _))
  rw [sum_const,nsmul_eq_mul,GridWindow.cost,mul_assoc]

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
