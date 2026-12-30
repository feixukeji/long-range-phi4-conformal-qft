import ConformalPhi4.Point.Stage

/-! 从任一实合并根开始，构造所有后继层可用的标记。
其费用按严格收缩率形成几何级数，无须假设以后还会合并。 -/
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

open Dynamics.Frame
local notation "γ" => Abstract.rate P.L (scalingDimension ε)
local notation "W" => wickPrice P ε Wick.Power.linear

def carryCap (P : Plan N) (C : ℝ) :=
  max (max 1 (2*C)) (max (movingPrice P) (remCap P C))

lemma carry_ge (P : Plan N) (C : ℝ) : 1 ≤ carryCap P C :=
  le_trans (le_max_left ..) (le_max_left ..)

def carryPrice (P : Plan N) (C ε : ℝ) :=
  carryCap P C / (Abstract.rate P.L (scalingDimension ε) *
    (1-Abstract.rate P.L (scalingDimension ε)))

omit [NeZero P.L] in
lemma carry_pos (A : D.Dynamics P ε) (C : ℝ) : 0 < carryPrice P C ε :=
  div_pos (zero_lt_one.trans_le (carry_ge P C)) (mul_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _) (sub_pos.mpr (rate_lt A)))

def singleStage (p q : Packet A) (a b c d : ℝ) : Stage A :=
  ⟨fun _ => p,fun _ => q,fun _ => q,false,false,a,b,c,d⟩

variable (G : F.Context U) (room : MarkRoom A) (he : P.A*ε ≤ P.cL) (hs : RegionSmall P H ε)
  {p q : Packet A} {M : ℝ}

include G room he hs in
theorem carry_path (n l r : ℕ) (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hM : 0 < M) (heq : carryCap P C * a = M * (b*(1-γ)))
    (hx : q.site = p.site) (hp : p.IsReal) (hq : q.IsReal)
    (hp' : Weighted t p (carryCap P C * a)) (hq' : Weighted t q (carryCap P C * a))
    (hv : Anchored.size q.value ≤ γ * a)
    (hd : Deduction A g m n p.site W (carryCap P C * a) p.seq q.seq True) :
    Stage.Fit g m r n l t Set.univ
      (singleStage p q (carryCap P C * a) M (b*(1-γ)) b) := by
  have hγ : 0 < γ := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  have hr := rate_lt A
  have hC := carry_ge P C
  have cp := G.cp
  induction l generalizing n p q a b t
  all_goals
    have hl : b*(1-γ) ≤ b := by nlinarith
    have hV : Stage.Valid g m n t (singleStage p q (carryCap P C * a) M (b*(1-γ)) b) := by
      refine ⟨hM,mul_pos hb (sub_pos.mpr hr),hl,hb',mul_pos (lt_of_lt_of_le zero_lt_one hC) ha,
        fun _ => ⟨rfl,rfl⟩,fun _ => hx,fun _ => hx,fun h => h,fun _ => rfl,
        fun h => (h rfl).elim,fun _ => hp,fun _ => hq,fun _ => hq,fun _ => hp',fun _ => hq',?_⟩
      intro _
      change Deduction _ _ _ _ _ _ _ _ _ (carryCap P C * a ≤ M * (b*(1-γ)))
      rwa [eq_true heq.le]
    have hP : Stage.Protected r Set.univ (singleStage p q (carryCap P C * a) M (b*(1-γ)) b) := by
      intro _ z _
      exact heq.le.trans (le_mul_of_one_le_right (by have := sub_pos.mpr hr; positivity)
        (stretch_one _ (sep_nn ..)))
    rw [Stage.Fit]
    refine ⟨hV,hP,?_⟩
  case zero =>
    exact fun _ => Or.inr ((Weighted.size hq' ht).trans (heq.le.trans
      (mul_le_of_le_one_right hM.le (hl.trans hb'))))
  case succ l ih =>
    obtain ⟨p',hs₁,hseq,hre,hsp⟩ := packet_free G room he n q hq
    obtain ⟨q',hs₂,hre',hv',hsp',hd'⟩ := packet_contract G room he hs n q hq
    let a' := γ * a
    have h₁ (c : ℝ) (hc : c ≤ carryCap P C) :
        c * Anchored.size q.value ≤ carryCap P C * a' :=
      mul_le_mul hc hv (apply_nonneg _ _) (zero_le_one.trans hC)
    have hpw := Weighted.of_spare (p := p') (hsp.mono
      (h₁ _ (le_trans (le_max_right ..) (le_max_left ..))))
    have hqw := Weighted.of_spare (p := q') (hsp'.mono
      (h₁ _ (le_trans (le_max_right ..) (le_max_right ..))))
    have hnew : carryCap P C * a' = M * ((b*γ)*(1-γ)) := by
      unfold a'
      rw [mul_left_comm,heq]
      ring
    have hx' := hs₂.trans hs₁.symm
    rw [hx',← hseq] at hd'
    have hh := ih (n+1) zero_le_one (mul_pos hγ ha) (mul_pos hb hγ)
      ((mul_le_of_le_one_right hb.le hr.le).trans hb') hnew hx' hre hre' hpw hqw
      (hv'.trans (mul_le_mul_of_nonneg_left hv hγ.le))
      (hd'.mono le_rfl (h₁ _ (le_trans (le_max_left ..) (le_max_right ..))))
    refine ⟨singleStage p' q' (carryCap P C * a') M (b*γ*(1-γ)) (b*γ),
      ⟨rfl,rfl,?_,?_,fun _ => hseq,?_⟩,hh.mono le_rfl (Set.subset_univ _)⟩
    · change b*(1-γ)+b*γ ≤ b
      linarith
    · intro _
      exact hs₁.trans (congrArg (parentMark P.L) hx)
    exact fun _ => hv.trans (le_mul_of_one_le_left (mul_nonneg hγ.le ha.le) hC)

include G room he hs in
theorem carry (n l r : ℕ) (ht : 0 ≤ t) (hp : p.IsReal) (hv : Weighted t p a) (ha : 0 < a) :
    ∃ q : Stage A, Stage.Fit g m r n l t Set.univ q ∧ q.diff = false ∧
      (∀ b, q.raw b = p) ∧ q.price = carryPrice P C ε * a := by
  have hγ : 0 < γ := Real.rpow_pos_of_pos (zero_lt_one.trans P.L1) _
  have hr := rate_lt A
  have hcap := carry_ge P C
  have hv' := ActivityBall.mono hv (show a ≤ carryCap P C * (a/γ) from
    (le_div_self ha.le hγ hr.le).trans (le_mul_of_one_le_left (by positivity) hcap))
  have heq : carryCap P C * (a/γ) = carryPrice P C ε * a * (1*(1-γ)) := by
    have := sub_pos.mpr hr
    unfold carryPrice
    field_simp
  refine ⟨_,carry_path G room he hs n l r ht (div_pos ha hγ) zero_lt_one le_rfl
    (mul_pos (carry_pos A C) ha) heq rfl hp hp hv' hv' ?_ ?_,rfl,fun _ => rfl,rfl⟩
  · rw [mul_div_cancel₀ _ hγ.ne']; exact hv.size ht
  exact (Deduction.same A g m n p.site W p.seq).mono le_rfl hv'.nn

end
end ConformalPhi4.Point
