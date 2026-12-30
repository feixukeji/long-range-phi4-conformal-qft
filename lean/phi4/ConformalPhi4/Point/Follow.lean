import ConformalPhi4.Point.Fork

/-! 将振幅引理的真轨道接到多标记递推，记录其周期代表。
进入中心后用自由传递逐层实现两个轨道之差。 -/
open Finset MeasureTheory Filter Topology
namespace ConformalPhi4.Point
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical Dynamics Volume Labels
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L]
  {ι : Type} [DecidableEq ι] {s : Finset ι} {i j : ι} {y : Blk} {B : Finset Blk}
  {n l r : ℕ} {a b t C H : ℝ} {U : PairPlan P}
  {F : Dynamics.Frame A g m C H}
variable {p q : ι → Stage A} {ν : Limit.Law} (d : Limit.PointCase F U ν)

open Dynamics.Frame EndPoint Initial FSp
variable {x z : E3} {k : ℕ} {J : Schedule P}

def feeFactor (P : Plan N) (ε : ℝ) :=
  Volume.unitCost P 1 * wickPrice P ε .linear + wickPrice P ε .linear

omit [NeZero P.L] in
lemma feeFactor_pos (A : D.Dynamics P ε) : 0 < feeFactor P ε :=
  add_pos (mul_pos (Volume.unitCost_pos ..) (wickPrice_pos A _)) (wickPrice_pos A _)

def stepFactor (P : Plan N) (C ε : ℝ) :=
  1 + 2*C + feeFactor P ε

def stepSum {e : LinearSite A g m k y x} (v : MovingState e) :=
  ∑ X ∈ Flow.sm P.L y, |v.coeff X|

structure Affordable (P : Plan N) (C ε fee cost charge : ℝ) : Prop where
  old : cost ≤ fee
  raw : 2*C*cost ≤ fee
  cut : charge ≤ fee
  now : 2*C*cost + charge * feeFactor P ε ≤ fee

omit [NeZero P.L] in
lemma affordable (A : D.Dynamics P ε) (hC : 0 < C) {c v f : ℝ}
    (ha : 0 ≤ a) (hc : c ≤ a) (hv : v ≤ a) (h : stepFactor P C ε * a ≤ f) :
    Affordable P C ε f c v := by
  have hp := feeFactor_pos A
  have h₁ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*C)
  have h₂ := mul_le_mul_of_nonneg_right hv hp.le
  unfold stepFactor at h
  constructor <;> nlinarith only [h,h₁,h₂,hc,hv,ha,mul_nonneg hC.le ha,mul_nonneg hp.le ha]

include d in
theorem follow_move {e : LinearSite A g m k y x}
    {e' : LinearSite A g m (k+1) (parentMark P.L y) ((P.L:ℝ)⁻¹ • x)}
    {v : MovingState e} {v' : MovingState e'} {p : Leaf A g m k a}
    (h : v.Step v' C H) (hp : p.tracks y v.value)
    (ht : Affordable P C ε b (Anchored.size v.value) (stepSum v)) :
    ∃ q : Leaf A g m (k+1) b, q.tracks (parentMark P.L y) v'.value ∧ p.Leads q := by
  obtain ⟨w,hw,hd⟩ := moving_deduct d.ready.1 d.ready.2.2.1 F h (Leaf.before hp)
  obtain ⟨r,hr,he,hr',hc⟩ := packet_free d.ctx d.ready.1 d.ready.2.2.1 k p.clean p.cleanReal
  rw [hp.1] at hr
  rw [Leaf.size hp] at hc
  let z : Packet A := ⟨_,e'.lev,_,w,hw⟩
  have hs : Spare z.value b := (moving_charge d.ctx h).mono ht.now
  have h₁ : Deduction A g m (k+1) r.site (wickPrice P ε .linear) b r.seq z.seq False := by
    rw [hr,he]; exact hd.mono le_rfl ht.cut
  let q : Leaf A g m (k+1) b := ⟨r,z,hr.symm,hr',v'.value_real,
    Weighted.of_spare (hc.mono ht.raw),Weighted.of_spare hs,h₁,v'.value_odd⟩
  exact ⟨q,⟨rfl,rfl⟩,hr.trans (congrArg _ (hp.1.symm.trans p.place)),he,
    (Leaf.size hp).le.trans ht.old⟩

include d in
theorem free_center (v : A.RealV) {p : Packet A}
    (hp : p.site = Δ₀) (he : p.value.val = v.val.val)
    (ho : oddMark (F.freeR k v)) (h₁ : Anchored.size v.val ≤ a)
    (h₂ : 2*C*Anchored.size v.val ≤ a) :
    ∃ q : Leaf A g m (k+1) a, q.tracks Δ₀ (F.freeR k v).val ∧
      q.raw.site = parentMark P.L p.site ∧ q.raw.seq = seqOne A g m k 0 p.seq ∧
      Anchored.size p.value ≤ a := by
  have hv : BeforeShift A {Δ₀} p.seq v.val.val := by rw [← he,← hp]; exact p.before
  have h := free_before d.ready.1 d.ready.2.2.1 F (F.step k) hv
  rw [(F.step k).free_formula F.critical,← F.free_formula,parent_origin] at h
  let z : Packet A := ⟨_,rfl,(F.freeR k v).val,_,h⟩
  have hs : Spare z.value a := ((Spare.free F.critical F.small d.ctx.cp d.ctx.step
    (F.step k) v.val).move (parent_origin P)).mono h₂
  have hz : z.IsReal := (F.freeR k v).property
  have hb : Anchored.size p.value = Anchored.size v.val := by
    apply (ENNReal.ofReal_eq_ofReal_iff (apply_nonneg _ _) (apply_nonneg _ _)).mp
    rw [Anchored.size_eq,Anchored.size_eq,he]
  exact ⟨Leaf.start _ hz hs ho,⟨rfl,rfl⟩,by rw [hp,parent_origin]; rfl,rfl,hb.le.trans h₁⟩

include d in
lemma centered_follow {v : ℕ → A.RealV}
    (hstep : ∀ j, k ≤ j → v (j+1) = F.freeR j (v j))
    (hodd : ∀ j, k ≤ j → oddMark (v j))
    (hcost : ∀ j, k ≤ j → Anchored.size (v j).val ≤ J.expense (j+1) ∧
      2*C*Anchored.size (v j).val ≤ J.expense (j+1))
    (j : ℕ) (p : J.Layer A g m j) (h : k ≤ j ∧ p.tracks Δ₀ (v j).val) :
    ∃ q : J.Layer A g m (j+1), (k ≤ j+1 ∧ q.tracks Δ₀ (v (j+1)).val) ∧ p.Leads q := by
  obtain ⟨hj,hp⟩ := h
  have he := hodd (j+1) (by omega)
  rw [hstep j hj] at he ⊢
  obtain ⟨q,hq,hy,hz,hs⟩ := free_center d _ hp.1 hp.2 he (hcost j hj).1 (hcost j hj).2
  exact ⟨q,⟨by omega,hq⟩,hy.trans (congrArg _ p.place),hz,hs⟩

end
end ConformalPhi4.Point
