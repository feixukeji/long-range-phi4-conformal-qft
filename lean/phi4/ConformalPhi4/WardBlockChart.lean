import ConformalPhi4.WardBlockShare

/-! A simultaneous lift of the physical background velocity. A chart
growing with the period suffices to represent all fixed cells, and its
root bound is inherited without any volume factor. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Polymer Extraction Ins Cluster
open Dynamics FSp JetN
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g m C B}
  {a : ℕ} [NeZero a] {n : ℕ} {y : Blk} {X : Finset Blk}
local instance (priority := high) chartVelocityEq (a : ℕ) : DecidableEq (Site a) :=
  Classical.typeDecidableEq _

variable {v : Data A} {r : ℕ} (ha : 2*r+2 ≤ a)
    (hv : ∀ Y, Regular (v Y)) (hs : SupportedOnPolymers P.L 0 v)
    (b : ℝ) (hb : 0 ≤ b) (hc : large A 0 0 P.κ v ≤ ENNReal.ofReal b)

def chartField (a r : ℕ) (A : D.Dynamics P ε) (v : Data A) : Activities a :=
  fun Y => if Y ⊆ chart a r then evalData A v (Y.image (block 0 ∘ unchart a r)) else 0

include ha hv in
omit [NeZero a] in
lemma chartField_local : Local (chartField a r A v) := by
  rw [local_iff]
  intro Y
  rw [chartField]
  split
  case isFalse => exact measurable_const
  case isTrue h =>
    have hl := (chart_lift ha).mono h
    have hm := local_activity (hv (Y.image (block 0 ∘ unchart a r)))
      (S := region 1 Y) (by
        intro x hx z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        refine ⟨_,(hl.sectionOn i hi).symm ▸ hi,fun j => ?_⟩
        simp only [Nat.cast_one,one_mul]
        exact mem_cube.mp (cb_sub_cube hz) j) 0
    simp only [zero_add] at hm
    exact hm

include ha hs in
omit [NeZero a] in
lemma chartField_supported : Supported (chartField a r A v) := by
  intro Y hy
  unfold chartField
  split
  · next h =>
    funext φ; exact hs _ (((chart_lift ha).mono h).not_poly hy P.odd.pos) _
  rfl

include ha hv hc hs in
lemma chartField_jet (Y : Finset (Site a)) :
    JetBd A.S.rg.h P.κ Y (chartField a r A v Y) (jetCost A.S.rg.h P.κ (chartField a r A v) Y) := by
  by_cases h : Conn Adj Y
  swap
  · rw [jetCost,chartField_supported ha hs Y h,cost_zero,ENNReal.toReal_zero]
    exact JetBd.zero _ _ _
  unfold jetCost
  rw [chartField]
  split
  case isFalse =>
    rw [cost_zero,ENNReal.toReal_zero]
    exact JetBd.zero _ _ _
  case isTrue hy =>
    have hl := (chart_lift ha).mono hy
    let Z := Y.image (block 0 ∘ unchart a r)
    have hn := le_polymerNorm P.odd.pos (by norm_num : (0:ℝ) ≤ 0)
      (hl.polymer h P.odd.pos 0) (fun V => fieldNorm A.S.rg.h P.κ (v V))
    have ht : fieldNorm A.S.rg.h P.κ (v Z) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hn.trans hc)
    let R := restrictSmooth A.S.rg.σ A.S.rg.hσ Z
    suffices JetBd A.S.rg.h P.κ Y (evalData A v Z)
        (fieldNorm A.S.rg.h P.κ (v Z)).toReal from this.sharpen
    obtain ⟨k,hk⟩ := hv Z
    intro φ hp ψ hf
    have he : along (evalData A v Z) φ ψ = fun t => k (R φ + t • R ψ) := by
      funext t; rw [along,evalData,← hk,map_add,map_smul]
    rw [he,reg_lift hp hl]
    refine ⟨k.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
    have hj := k.line_bound (h_pos A) (ENNReal.toReal_nonneg (a := fieldNorm A.S.rg.h P.κ (v Z)))
      (κ := P.κ) (by rw [ENNReal.ofReal_toReal ht,hk]) (R φ) (R ψ)
      (lifted_direction hl (h_pos A).le hf) 0
    rw [zero_smul,add_zero] at hj
    exact hj

include ha hv hc hs hb in
theorem chartField_bound : NormBound A P.κ (chartField a r A v) b := by
  let K := chartField a r A v
  have hS := chartField_supported ha hs
  refine seed_norm (chartField_local ha hv) hS
    (k := jetCost A.S.rg.h P.κ K) ⟨fun _ => ENNReal.toReal_nonneg,fun i => ?_⟩
    (chartField_jet ha hv hs b hc)
  let s := univ.powerset.filter (fun Y : Finset (Site a) => i ∈ Y)
  let T := s.filter (fun Y => Conn Adj Y ∧ Y ⊆ chart a r)
  let y := block 0 (unchart a r i)
  let U := {Y : Finset Blk // IsPoly P.L 0 Y ∧ y ∈ Y}
  let g := fun Y : U => polymerWeight P.L 0 Y.val * fieldNorm A.S.rg.h P.κ (v Y.val)
  have hu : ∑' Y : U, g Y ≤ large A 0 0 P.κ v :=
    le_iSup (fun z : {z : Blk // z.lev = 0} =>
      ∑' Y : {Y : Finset Blk // IsPoly P.L 0 Y ∧ z.val ∈ Y},
        polymerWeight P.L 0 Y.val * fieldNorm A.S.rg.h P.κ (v Y.val)) ⟨y,rfl⟩
  have ht (Y : T) := (mem_filter.mp Y.property).2
  have hl (Y : T) := (chart_lift ha).mono (ht Y).2
  let p : T → U := fun Y => ⟨Y.val.image (block 0 ∘ unchart a r),
    (hl Y).polymer (ht Y).1 P.odd.pos 0,mem_image_of_mem _ (mem_filter.mp
      (mem_filter.mp Y.property).1).2⟩
  have hin : Function.Injective p := by
    have e (Y : T) : project a (p Y).val = Y.val := (hl Y).project_blocks _
    exact fun Y W h => Subtype.ext ((e Y).symm.trans
      ((congrArg (fun z : U => project a z.val) h).trans (e W)))
  have hsum := (ENNReal.sum_le_tsum (f := g) (T.attach.image p)).trans (hu.trans hc)
  rw [sum_image hin.injOn] at hsum
  refine weighted_real (u := fun X => hCost A.S.rg.h P.κ X (K X)) hb ?_
  rw [← sum_subset (filter_subset (fun Y => Conn Adj Y ∧ Y ⊆ chart a r) s) ?_,← sum_attach]
  · refine (sum_le_sum ?_).trans hsum
    intro Y _
    have hcard : (p Y).val.card = Y.val.card := card_image_of_injOn (fun _ hi _ hj h =>
      (hl Y).injOn hi hj (congrArg Blk.pos h))
    unfold g
    rw [polymerWeight,hcard,zero_mul,Real.rpow_zero,one_mul]
    exact mul_le_mul_of_nonneg_left ((hl Y).jet_cost (h_pos A) P.κ hv
      (fun φ _ => by unfold K; rw [chartField,if_pos (ht Y).2])).1 zero_le
  intro Y hy hn
  have hz : K Y = 0 := by
    by_cases h : Conn Adj Y
    · exact if_neg (fun ht => hn (mem_filter.mpr ⟨hy,h,ht⟩))
    exact hS Y h
  rw [hz,cost_zero,mul_zero]

def chartVelocity (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) :
    Sequence := fun a _ => chartField a (a/3) A (dotK A g m n x)

theorem chartVelocity_agrees (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (x : A.Tangent) :
    Agrees A (chartVelocity A g m n x) (dotK A g m n x) := by
  intro X hX
  obtain ⟨r,hr⟩ := (window_eventually hX).exists
  filter_upwards [eventually_ge_atTop (3*r+6)] with a ha _ φ _
  have hs := hr.trans (window_mono (show r ≤ a/3 by omega))
  rw [chartVelocity,chartField,if_pos (chart_contains a hs),chart_section (by omega) hs]

theorem chartVelocity_lift (F : Dynamics.Frame A g m C B)
    {x : A.Tangent} (hx : ‖x‖ ≤ 1/10) (n : ℕ) :
    DerivativeLift A g m n x (chartVelocity A g m n x) := by
  refine ⟨chartVelocity_agrees A g m n x, dotKPrice A,?_⟩
  filter_upwards [eventually_ge_atTop 6] with a ha _
  exact chartField_bound (r := a/3) (by omega) (F.critical.dotK_regular n x) (dotK_support A g m n x)
    _ (dotKPrice_pos A).le (F.critical.dotK_large F.small hx n)

end
end ConformalPhi4.Volume
