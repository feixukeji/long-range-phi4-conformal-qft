import ConformalPhi4.UV.Centers
import ConformalPhi4.UV.Powers

/-! 比较两个块长的调谐质量。先用 t = 1, 2 消去共同观测量中的
四次项，再用质量递推向前多走一步，避免最后可用层的编号问题。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV
open BMS DCutoff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def firstOrder (g m d H₂ H₄ t : ℝ) :=
  -t^4 * g * H₄ + t^2 * (6*d*g-m) * H₂

/-- 两套一阶公式作用于同一裸测度，去掉共同自由场项。 -/
def TwoTests (ε C c g m g' m' : ℝ) : Prop :=
  ∃ (d H₂ H₄ : ℝ) (Z : ℝ → ℝ), |d| ≤ C ∧ c ≤ H₂ ∧ c ≤ H₄ ∧
    ∀ t : ℝ, t = 1 ∨ t = 2 →
      |Z t - firstOrder g m d H₂ H₄ t| ≤ C*ε^2 ∧
      |Z t - firstOrder g' m' d H₂ H₄ t| ≤ C*ε^2

variable {ε C c g m g' m' : ℝ}

theorem TwoTests.separate (h : TwoTests ε C c g m g' m') (hc : 0 < c) (hC : 0 ≤ C) :
    |g-g'| ≤ C/c * ε^2 ∧ |m-m'| ≤ (6*C+3) * (C/c) * ε^2 := by
  obtain ⟨d,H₂,H₄,Z,hd,h₂,h₄,h⟩ := h
  have diff (t) (ht : t = 1 ∨ t = 2) :
      |firstOrder g m d H₂ H₄ t - firstOrder g' m' d H₂ H₄ t| ≤ 2*(C*ε^2) := by
    refine (abs_sub_le _ (Z t) _).trans ?_
    rw [abs_sub_comm _ (Z t),two_mul]
    exact add_le_add (h t ht).1 (h t ht).2
  have h₁ := abs_le.mp (diff 1 (Or.inl rfl))
  have h₂' := abs_le.mp (diff 2 (Or.inr rfl))
  unfold firstOrder at h₁ h₂'
  have hp := mul_nonneg hC (sq_nonneg ε)
  have scalar (x z B : ℝ) (hz : c ≤ z) (hx : |x*z| ≤ B*ε^2) : |x| ≤ B/c*ε^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    rw [abs_mul,abs_of_pos (hc.trans_le hz)] at hx
    exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans hx
  have hg : |g-g'| ≤ C/c * ε^2 :=
    scalar _ H₄ C h₄ (abs_le.mpr (by constructor <;> linarith only [h₁,h₂',hp]))
  have hm : |6*d*(g-g')-(m-m')| ≤ 3*C/c * ε^2 :=
    scalar _ H₂ (3*C) h₂ (abs_le.mpr (by constructor <;> linarith only [h₁,h₂',hp]))
  refine ⟨hg,?_⟩
  have hmd : |6*d*(g-g')| ≤ (6*C)*(C/c * ε^2) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hg (abs_nonneg _) (by positivity)
  have hsub := abs_sub (6*d*(g-g')) (6*d*(g-g')-(m-m'))
  rw [sub_sub_cancel] at hsub
  exact hsub.trans ((add_le_add hmd hm).trans_eq (by ring))

section
variable {R W : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {F : FlowMap R W}
  {a b d w x y x' y' κ r : ℝ}

lemma start_box (H : Bounds F a b d w x y x' y' κ r)
    (hg : |g| ≤ 1/32 * a) (hm : |m| ≤ 1/4 * b) :
    nrm a b d w ((g,m,0,0) : State R W) ≤ 1/4 := by
  simp only [nrm,norm_zero,zero_div,max_self,abs_div,abs_of_pos H.a_pos,abs_of_pos H.b_pos]
  exact max_le ((div_le_iff₀ H.b_pos).mpr hm)
    (max_le ((div_le_iff₀ H.a_pos).mpr (by linarith [H.a_pos])) (by norm_num))

lemma next_box (H : Bounds F a b d w x y x' y' κ r) (u : State R W)
    (hu : nrm a b d w u ≤ 1/4) (hm : |(F.f u).2.1| ≤ 1/4 * b) :
    nrm a b d w (F.f u) ≤ 1/4 := by
  let z := ofState a b d w u
  have ez : toState a b d w z = u :=
    toState_ofState H.a_pos.ne' H.b_pos.ne' H.d_pos.ne' H.c_pos.ne' _
  have hz := (mem_box_iff H z).mpr (by rw [ez]; exact hu)
  have hf := toState_step H z
  rw [ez] at hf
  rw [← hf,← mem_box_iff H]
  refine ⟨?_,(flowHyp H).U_maps _ hz⟩
  rw [← hf] at hm
  unfold toState at hm
  simp only [abs_mul, abs_of_pos H.b_pos] at hm
  exact le_of_mul_le_mul_left (hm.trans_eq (mul_comm _ _)) H.b_pos

end

variable {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {N' : NoiseBasis σ}
  {P : Plan N} {Q : Plan N'} {D : DCutoff}
  {A : D.Dynamics P ε} {A' : D.Dynamics Q ε}

/-- 只在尚未离开盒的有限前缀上要求质量读数。 -/
def MassBound (A : D.Dynamics P ε) (g m K : ℝ) :=
  ∀ n, (∀ i ≤ n, A.S.rg.size (A.path g m i) ≤ 1/4) →
    |(A.path g m n).2.1| ≤ K * ε^2

theorem MassBound.stays {K : ℝ} (h : MassBound A g m K)
    (hg : |g - D.center P.L ε| ≤ 1/32 * A.S.rg.a)
    (hm : |m| ≤ 1/4 * A.S.rg.b)
    (hb : (A.S.rg.lam * K + P.C) * ε^2 ≤ 1/4 * A.S.rg.b) :
    A.stays (A.start g m) := by
  have H := A.J.autonomous_bounds A.budget
  have hv := H.bounds P.large A.small
  have aux (n) : ∀ i ≤ n, A.S.rg.size (A.path g m i) ≤ 1/4 := by
    induction n with
    | zero =>
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact start_box hv hg hm
    | succ n ih =>
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · have hn := ih n le_rfl
        rw [Dynamics.path,Function.iterate_succ_apply']
        refine next_box hv _ hn ?_
        have hr := H.rho_bd _ (hn.trans (by norm_num))
        rw [Real.rpow_two] at hr
        change _ ≤ P.C * ε^2 at hr
        change |A.S.rg.lam * (A.path g m n).2.1 + A.J.flow.rho (A.path g m n)| ≤ _
        refine (abs_add_le _ _).trans ?_
        have hl : 0 < A.S.rg.lam := hv.lam_pos
        rw [abs_mul,abs_of_pos hl]
        exact (add_le_add (mul_le_mul_of_nonneg_left (h n ih) hl.le) hr).trans
          ((le_of_eq (by ring)).trans hb)
      · exact ih _ (Nat.le_of_lt_succ hi')
  exact fun n => aux n n le_rfl

def PairTests (A : D.Dynamics P ε) (A' : D.Dynamics Q ε) (g m C c : ℝ) :=
  ∀ n, (∀ i ≤ n, A.S.rg.size (A.path g m i) ≤ 1/4) →
    ∃ (j : ℕ) (s : ℝ), 1 ≤ s ∧ s ≤ (Q.L:ℝ) ∧
      (P.L:ℝ)^n = (Q.L:ℝ)^j * s ∧
      TwoTests ε C c (A.S.rg.gbar + (A.path g m n).1) (A.path g m n).2.1
        (s^ε * (A'.S.rg.gbar + (A'.path g m j).1))
        (s^((3+ε)/2) * (A'.path g m j).2.1)

def matchCost (Q : Plan N') (C c : ℝ) := (6*C+3) * (C/c) + (Q.L:ℝ)^2 * Q.C

theorem PairTests.mass (h : PairTests A A' g m C c) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : A'.Critical g m) : MassBound A g m (matchCost Q C c) := by
  intro n hn
  obtain ⟨j,s,hs,hs',_,h⟩ := h n hn
  have hb := (h.separate hc hC).2
  have hs₂ : s^((3+ε)/2) ≤ (Q.L:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le hs (by linarith [A.small.half] :
      (3+ε)/2 ≤ 2)).trans (Real.rpow_le_rpow (zero_le_one.trans hs) hs' (by norm_num))
  have hm := ht.2.2.1 j
  rw [Real.rpow_two] at hm
  have hm' : |s^((3+ε)/2) * (A'.path g m j).2.1| ≤ (Q.L:ℝ)^2 * (Q.C * ε^2) := by
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _)]
    exact mul_le_mul hs₂ hm (abs_nonneg _) (sq_nonneg _)
  have hab (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa using abs_sub_le a b 0
  refine (hab _ _).trans ((add_le_add hb hm').trans_eq ?_)
  unfold matchCost; ring

end
end ConformalPhi4.Flow.FC.UV
