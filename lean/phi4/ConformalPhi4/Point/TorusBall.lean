import ConformalPhi4.Point.ManyRoute

/-! 多标记取系数所用的小球。输入可以是任意有限活动度之和，
不要求只有两个根。半径不随环面大小改变。 -/
open Finset MeasureTheory
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Classical JetN
local instance (priority := high) manyEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m b c κ : ℝ} {A : D.Dynamics P ε} {a : ℕ} [NeZero a] {u v : Activities a}

lemma NormBound.scale (hu : NormBound A κ u b) (z : ℂ) :
    NormBound A κ (z • u) (‖z‖*b) := by
  obtain ⟨hl,hs,k,hk,hb,hj⟩ := hu
  refine ⟨?_,?_,fun X => ‖z‖*k X,?_,⟨fun X => mul_nonneg (norm_nonneg _) (hb.nonneg X),?_⟩,
    fun X => (hj X).smul z⟩
  · exact (local_iff _).mpr fun X => measurable_const.mul ((local_iff _).mp hl X)
  · intro X hx
    rw [Pi.smul_apply,hs X hx,smul_zero]
  · intro X hx
    simp only [hk X hx,mul_zero]
  intro x
  unfold rootSum
  simp_rw [mul_left_comm _ ‖z‖,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hb.bound x) (norm_nonneg _)

lemma NormBound.add (hu : NormBound A κ u b) (hv : NormBound A κ v c) :
    NormBound A κ (u+v) (b+c) := by
  obtain ⟨hl,hs,k,hk,hb,hj⟩ := hu
  obtain ⟨hl',hs',k',hk',hc,hj'⟩ := hv
  exact ⟨fun X => Subring.add_mem _ (hl X) (hl' X),
    fun X hx => by rw [Pi.add_apply,hs X hx,hs' X hx,zero_add],k+k',
    fun X hx => by rw [Pi.add_apply,hk X hx,hk' X hx,zero_add],
    hb.add hc,fun X => (hj X).add (hj' X)⟩

lemma NormBound.mono_price (hu : NormBound A κ u b) (h : b ≤ c) :
    NormBound A κ u c := by
  obtain ⟨hl,hs,k,hk,hb,hj⟩ := hu
  exact ⟨hl,hs,k,hk,hb.replace (by positivity) hb.nonneg (fun _ => le_rfl) h,hj⟩

lemma NormBound.sum {ι : Type} {u : ι → Activities a} {b : ι → ℝ} {s : Finset ι}
    (hu : ∀ i ∈ s, NormBound A κ (u i) (b i)) :
    NormBound A κ (∑ i ∈ s, u i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero_mark_bound ..
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hu i (mem_insert_self ..)).add (ih fun _ h => hu _ (mem_insert_of_mem h))

variable [NeZero P.L]

theorem norm_bulk (room : MarkRoom A) (h : A.Critical g m) (n : ℕ) (ha : 29 ≤ a) :
    NormBound A P.κ (torusK A g m n a) (threshold P / 3) := by
  have hh := (torusK_bounds room.toRoom h n ha).1
  exact ⟨torusK_local A g m n,torusK_supported A g m n,bulkCost a A g m n,
    jetCost_supported (torusK_supported A g m n) _ _,
    hh.replace (by positivity) hh.nonneg (fun _ => le_rfl) room.bulk,
    fun X => ((torusK_uniform room.toRoom h n ha).1 X).1⟩

def torusStep (a : ℕ) [NeZero a] (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    (K : Activities (a*P.L)) : Activities a :=
  fun X φ => (actual a A g m n φ).output (lawAt A a) (inNoise (L := P.L) ε φ K) X

theorem torusStep_small (room : MarkRoom A) (ha : 29 ≤ a) (he : P.A*ε ≤ P.cL)
    (h : A.Critical g m) (n : ℕ) {K : Activities (a*P.L)}
    (hw : NormBound A (2*P.κ) K (threshold P)) :
    NormBound A P.κ (torusStep a A g m n K) (1/27) := by
  let r := sourceEnvelope A 0 (lawAt A a)
  have hr : CubeBound (lawAt A a) r := source_cube A (lawAt_spec A a) (located_zero ∅).1
  have ho := (hw.controlled.unweighted (A := A) (a := a) (r := sourceCost A a 0)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))).output ha h n room.triple he
    (sourceCost_moments A a (located_zero ∅).1)
  have hs : Supported (torusStep a A g m n K) := by
    intro X hX; funext φ
    have hK : Supported (inNoise (L := P.L) ε φ K) := by
      intro Y hy; funext ζ; simp [inNoise,hw.2.1 Y hy]
    exact Slice.output_supported _ _ (by exact_mod_cast P.L1) hK X hX
  obtain ⟨hl,_,k,hk,hb,hj⟩ := hw
  have h₁ : Charge a A 0 0 1 r (fun φ => inNoise (L := P.L) ε φ K) k := by
    have eq : (fun φ Y => (1:Sm → ℂ) * inNoise (L := P.L) ε φ K Y) =
        (fun φ => inNoise (L := P.L) ε φ K) := by simp
    rw [← eq]
    refine charge_of_jet le_rfl hr.lower hl hb.nonneg hj _ measurable_const hb.nonneg ?_
    intro Y _ ζ
    change ‖(1:ℂ)‖ * _ ≤ _
    rw [norm_one,one_mul]
    exact (le_mul_of_one_le_right (hb.nonneg Y) (twoCost_one le_rfl _ _ _)).trans
      (le_mul_of_one_le_right (mul_nonneg (hb.nonneg _) (zero_le_one.trans (twoCost_one le_rfl _ _ _)))
        (atCost_one (hr.lower _) _ _))
  let d := stepCost a P.L 12 (pCost A) (diskRate (diskRadius A)) k
  have hd := marked_numerical room ha hk hb
  have hx (X) : JetBd A.S.rg.h P.κ X (torusStep a A g m n K X) (d X) := by
    have e := h₁.output ha h room.small n (lawAt_spec A a) room.triple le_rfl hr room.disk X
    simpa only [parentCost,twoCost,atCost,ite_self,one_mul] using! e
  refine ⟨ho.1,hs,_,jetCost_supported hs A.S.rg.h P.κ,?_,fun X => (hx X).sharpen⟩
  exact hd.replace (by positivity) (fun _ => ENNReal.toReal_nonneg)
    (fun X => ENNReal.toReal_le_of_le_ofReal (hd.nonneg X) (hx X).cost) le_rfl

end
end ConformalPhi4.Volume
