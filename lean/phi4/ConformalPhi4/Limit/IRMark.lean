import ConformalPhi4.Limit.RootIntegral
import ConformalPhi4.Limit.Prefix

/-! 在末端减去实际传播的零源单位。单块阶段之前标量为零。
读二阶时在单块阶段只取偶投影。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Volume Classical
open Abstract (Budget Source)

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ K R M : ℝ} {A : D.Dynamics P ε} {n r m : ℕ} {f : Test}

def reducedMark (A : D.Dynamics P ε) (g μ : ℝ) (n r : ℕ) (f : Test) (m : ℕ) : Data A :=
  run A g μ n (blocks r) f (offset A n f) m -
    scalar A g μ n r f (m-(r+1)) • seed A g μ (n+(r+1)) (m-(r+1))

def reducedEven (A : D.Dynamics P ε) (g μ : ℝ) (n r : ℕ) (f : Test) (m : ℕ) : Data A :=
  if m < r+1 then reducedMark A g μ n r f m else part A 1 (reducedMark A g μ n r f m)

lemma reduced_before (hm : m < r+1) :
    reducedMark A g μ n r f m = run A g μ n (blocks r) f (offset A n f) m := by
  rw [reducedMark,Nat.sub_eq_zero_of_le hm.le,scalar,zero_smul,sub_zero]

lemma reduced_after {x : Center A} (i : ℕ)
    (hx : x.val = run A g μ n (blocks r) f (offset A n f) (r+1+i) -
      scalar A g μ n r f i • seed A g μ (n+(r+1)) i) :
    reducedMark A g μ n r f (r+1+i) = x.val ∧
      reducedEven A g μ n r f (r+1+i) = (symPart A x).val := by
  have e : reducedMark A g μ n r f (r+1+i) = x.val := by
    rw [reducedMark,Nat.add_sub_cancel_left,hx]
  refine ⟨e,?_⟩
  rw [reducedEven,if_neg (by omega),e]
  funext X φ; simp only [part,one_mul,even_eval]

def RootControl (A : D.Dynamics P ε) (g μ : ℝ) (n r : ℕ) (f : Test)
    (K : ℝ) (c b e : ℕ → ℝ) :=
  Source K (s P ε) (decay P ε) c b e ∧ |c 0| + b 0 ≤ K ∧
    ∀ m, RootSize A (reducedMark A g μ n r f m) (4*b m) ∧
      RootSize A (reducedEven A g μ n r f m) (4*e m)

set_option maxHeartbeats 800000 in
theorem Input.ir_norm (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∀ R M : ℝ, 0 ≤ M →
      ∀ r : ℕ, R+2 ≤ (r:ℝ) → ∃ J, Budget J (s P ε) (decay P ε) ∧
      ∀ g μ, A.Critical g μ → 0 < g → ∀ n (f : Test), BoundedTest R M f →
        ∃ c b e, RootControl A g μ n r f J c b e := by
  obtain ⟨U,hU⟩ := hm.source
  obtain ⟨C,hC,hsh⟩ := hm.shift
  filter_upwards [h.source hm hK hl hw hw',hU,hsh,costs_small P 0 (d := 1) one_pos]
    with ε hs hU hsh he
  intro A R M hM r hr
  obtain ⟨Q,B,hq,ht⟩ := hs A R M hM
  let T := testMass R M
  have hT : 0 ≤ T := by unfold T testMass; positivity
  obtain ⟨hp,hsrc⟩ := hU T hT
  let F := initialCost A M r
  have hF : 0 ≤ F := by unfold F initialCost shiftCost unitCost; positivity
  let G := max (2 * (B^(r+1) * F)) ((1 + (U T*T+C))^(r+1) * F)
  let J := max 1 (max G (Q / (s P ε ^ (r+1))^2))
  have hj : 1 ≤ J := le_max_left _ _
  have hgj : G ≤ J := (le_max_left ..).trans (le_max_right ..)
  have hjq : Q ≤ J * (s P ε ^ (r+1))^2 := by
    have := hq.pos
    exact (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans (le_max_right ..))
  refine ⟨J,budget A hj,fun g μ hc hg n f hf => ?_⟩
  obtain ⟨b,e,hs',hb,hv⟩ := ht r hr g μ hc hg n f hf
  let a := Limit.scalar A g μ n r f
  have ha : a 0 = 0 := scalar.eq_1 ..
  have hb' : b 0 ≤ G := (le_add_of_nonneg_left (abs_nonneg _)).trans
    (hb.trans (le_max_left _ _))
  obtain ⟨hs'',h₀⟩ := prefix_source hq hs' ha hb' hjq (zero_le_one.trans hj)
  refine ⟨_,_,_,hs'',h₀.trans hgj,fun m => ?_⟩
  by_cases hlt : m < r+1
  · rw [reducedEven,if_pos hlt,reduced_before hlt,prefixAt,prefixAt,if_pos hlt,if_pos hlt]
    have h₁ := rootSize_run hsrc hsh hc he.1 he.2.1 n m hf hr hf.mass hp.le hC.le
    have h₂ : (U T*T+C)^m * F ≤ G := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hF) (le_max_right _ _)
      exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hlt.le)
    have h₃ := h₁.mono (h₂.trans (le_mul_of_one_le_left ((hs'.nonneg 0).trans hb') (by norm_num : (1:ℝ) ≤ 4)))
    exact ⟨h₃,h₃⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
  obtain ⟨_,_,x,hx,hd,he⟩ := hv i
  obtain ⟨h₁,h₂⟩ := reduced_after i hx
  rw [h₁,h₂,prefixAt_add,prefixAt_add,hd,he]
  exact ⟨(rootSize_center x).mono (le_of_eq (by ring)),
    (rootSize_center _).mono (le_of_eq (by ring))⟩

end
end ConformalPhi4.Limit
