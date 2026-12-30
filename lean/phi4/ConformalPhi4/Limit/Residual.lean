import ConformalPhi4.Limit.Dyadic

open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff
variable {u : Sm} {B : ℝ} {n : ℕ}

lemma Weighted.move (h : Weighted n B u) (hb : 0 ≤ B)
    {l} (hl : List.length l ≤ n) {x y : E3} (hy : y ∈ Metric.closedBall x 1) :
    |(pw l u : E3 → ℝ) y| ≤ 16 * B * wt4 x :=
  (h l hl y).trans ((mul_le_mul_of_nonneg_left (wt4_move hy) hb).trans_eq (by ring))

lemma Weighted.coarse (h : Weighted n B u) (hb : 0 ≤ B) (i : ℕ) :
    Weighted n (B*32) (u - cvl (dyadic i) u) := by
  intro l hl x
  have H : |(cvl (dyadic i) (pw l u) : E3 → ℝ) x| ≤ 16*B*wt4 x := by
    have hv : ∀ z, (dyadic i : E3 → ℝ) z ≠ 0 → |(pw l u : E3 → ℝ) (x-z)| ≤ 16*B*wt4 x := by
      intro z hz
      apply h.move hb hl
      rw [Metric.mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
      exact (dyadic_small i hz).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hf := cvl_bd (dyadic_cs i) hv
    simpa only [abs_of_nonneg (dyadic_pos i _),dyadic_mass,one_mul] using hf
  rw [map_sub,pw_cvl_right (dyadic_cs i)]
  change |(pw l u : E3 → ℝ) x - _| ≤ _
  refine (abs_sub _ _).trans ((add_le_add (h l hl x) H).trans ?_)
  linarith only [mul_nonneg hb (wt4_pos x).le]

lemma Weighted.fine (h : Weighted (n+1) B u) (hb : 0 ≤ B) {i j : ℕ} (hi : i ≤ j) :
    Weighted n (B*(48*(1/2)^i)) (u - cvl (dyadic j) u) := by
  intro l hl x
  let v : E3 → ℝ := pw l u
  have hi' : Integrable (dyadic j : E3 → ℝ) := (sm_cont (dyadic j)).integrable_of_hasCompactSupport (dyadic_cs j)
  have hs : (∫ z, (dyadic j : E3 → ℝ) z * (v x - v (x-z))) =
      v x - (cvl (dyadic j) (pw l u) : E3 → ℝ) x := by
    simp only [mul_sub]
    rw [integral_sub (hi'.mul_const _) (cvl_int (dyadic_cs j) (h := pw l u) x),
      integral_mul_const,dyadic_mass,one_mul,cvl_apply (dyadic_cs j)]
  rw [map_sub,pw_cvl_right (dyadic_cs j)]
  change |v x - (cvl _ _ : E3 → ℝ) x| ≤ _
  rw [← hs,← Real.norm_eq_abs]
  let C := B * (48*(1/2)^i) * wt4 x
  refine (norm_integral_le_of_norm_le (hi'.mul_const C)
    (ae_of_all _ fun z => ?_)).trans_eq (by rw [integral_mul_const,dyadic_mass,one_mul])
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (dyadic_pos j z)]
  by_cases hz : (dyadic j : E3 → ℝ) z = 0
  · simp [hz]
  have hz' := (dyadic_small j hz).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)
  have hy : x-z ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hz'.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hd (ν : Fin 3) (y) (hy : y ∈ Metric.closedBall x 1) :
      |(pd ν (pw l u) : E3 → ℝ) y| ≤ 16 * B * wt4 x :=
    h.move hb (l := ν :: l) (Nat.succ_le_succ hl) hy
  have H := Cpt.lip_conv (convex_closedBall x 1) hd hy (Metric.mem_closedBall_self zero_le_one)
  rw [sub_sub_cancel] at H
  refine mul_le_mul_of_nonneg_left (H.trans ?_) (dyadic_pos j _)
  have := wt4_pos x
  exact (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ 3 * (16 * B * wt4 x))).trans_eq
    (by unfold C; ring)

def residual (f : Test) : ℕ → Sm
  | 0 => raw f
  | i+1 => residual f i - cvl (dyadic i) (residual f i)

open SchwartzSep (P)
set_option maxRecDepth 6000
lemma residual_coarse (f : Test) (i : ℕ) :
    Weighted 16 (2^16 * P R3 16 f * 32^i) (residual f i) := by
  have := apply_nonneg (P R3 16) f
  induction i with
  | zero => simpa only [residual,pow_zero,mul_one] using raw_weighted f
  | succ i ih =>
    rw [residual,pow_succ _ i,← mul_assoc]
    exact ih.coarse (by positivity) i

lemma residual_fine (f : Test) (i d : ℕ) (hd : d ≤ 16) :
    Weighted (16-d) (2^16 * P R3 16 f * 32^i * (48*(1/2)^i)^d) (residual f (i+d)) := by
  have := apply_nonneg (P R3 16) f
  induction d with
  | zero => simpa only [Nat.sub_zero,Nat.add_zero,pow_zero,mul_one] using residual_coarse f i
  | succ d ih =>
    have h := ih (by omega)
    rw [show 16-d = 16-(d+1)+1 by omega] at h
    rw [Nat.add_succ i d,residual,pow_succ _ d,← mul_assoc]
    exact h.fine (by positivity) (Nat.le_add_right _ _)

def dConst : ℝ := 2^16 * (48*2048)^16

def dCoeff (i : ℕ) : ℝ := dConst * (1/2048)^i

lemma dConst_pos : 0 < dConst := by unfold dConst; positivity

lemma dCoeff_pos (i : ℕ) : 0 < dCoeff i := mul_pos dConst_pos (by positivity)

lemma dCoeff_zero : Tendsto dCoeff atTop (𝓝 0) := by
  unfold dCoeff
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2048)
      (by norm_num)).const_mul dConst

theorem residual_bound (f : Test) (i : ℕ) (x : E3) :
    |(residual f i : E3 → ℝ) x| ≤ dCoeff i * P R3 16 f * wt4 x := by
  have hp := apply_nonneg (P R3 16) f
  have hw := wt4_pos x
  rcases le_total i 16 with hi|hi
  · refine (residual_coarse f i [] (by simp) x).trans ?_
    have h1 : (32:ℝ)^i ≤ 48^16 := by
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (32:ℝ) ≤ 48) i).trans
        (pow_le_pow_right₀ (by norm_num) hi)
    have h2 : (1/2048:ℝ)^16 ≤ (1/2048)^i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    have h3 : (2:ℝ)^16 * 48^16 ≤ dCoeff i :=
      (show (2:ℝ)^16 * 48^16 = dConst * (1/2048)^16 by unfold dConst; norm_num).le.trans
        (mul_le_mul_of_nonneg_left h2 dConst_pos.le)
    exact mul_le_mul_of_nonneg_right (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3) hp) hw.le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  refine (residual_fine f k 16 le_rfl [] (by simp) x).trans_eq ?_
  rw [dCoeff,dConst,pow_add,mul_pow,← pow_mul,mul_comm k 16,pow_mul]
  have h : (32:ℝ)^k * ((1/2)^16)^k = (1/2048)^k := by rw [← mul_pow]; norm_num
  rw [show (1/2048:ℝ)^k = 32^k * ((1/2)^16)^k from h.symm]
  ring

end
end ConformalPhi4.Limit
