import ConformalPhi4.Limit.Infrared

/-! 固定空间截断与体积参数分开。在一个胞腔内，导数核也能精确去掉非零镜像。
此处不要求对随 q 移动的插入有极限。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Ward1 (DD KK VF)
variable {a p s Δ : ℝ} {C : Sm} (D : DCutoff) (hd : 1 ≤ 2*Δ)
  (hs : 0 ≤ s) (ht : s ≤ 1) (ha : 0 < a) (hap : a ≤ p)
  (hC : ∀ z, (C : E3 → ℝ) z = ∑' k : DCutoff.Grid, D.P Δ s 1 (euclid z + shift p k))
  (hr : 1 ≤ s * (p/4))

lemma cell_small {x : E3} (hx : ‖x‖ < p/2) : cellWeight p x = 1 := by
  refine if_pos fun i => ?_
  have h := abs_lt.mp ((norm_le_pi_norm x i).trans_lt hx : |x i| < p/2)
  exact ⟨h.1.le,h.2⟩

lemma cell_large {x : E3} (hx : cellWeight p x ≠ 0) : ‖x‖ ≤ p/2 := by
  have h : euclid x ∈ cell p := by_contra fun h => hx (if_neg h)
  have ht (i) : |x i| ≤ p/2 := abs_le.mpr ⟨(h i).1,(h i).2.le⟩
  exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (ht 0))).mpr ht

include ha hap in
lemma fixed_vf (α : ℝ) (b : R3) : VF (truncated ha α b) (sigma ha α b) (cellWeight p) := by
  refine { truncated_vf ha α b with one := ?_ }
  intro x hx
  apply truncated_outside
  have ht := le_of_not_gt fun h => hx (cell_small h)
  have h : ‖x‖ ≤ ‖euclid x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun k => PiLp.norm_apply_le (euclid x) k
  linarith

include hC hr ht in
lemma window_cov {z : E3} (hz : ‖z‖ < 3*p/4) :
    (C : E3 → ℝ) =ᶠ[𝓝 z] (D.shellIntegral hd hs : E3 → ℝ) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  rw [hC,tsum_eq_single (0 : DCutoff.Grid),D.shell_value hd hs ht]
  · rw [show shift p 0 = 0 by ext i; simp [shift],add_zero]; rfl
  intro k hk
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  have hi' : 1 ≤ |(k i : ℝ)| := by
    change k i ≠ 0 at hi
    exact_mod_cast (show (1:ℤ) ≤ |k i| from by have := abs_pos.mpr hi; omega)
  apply D.P_support _ _ hs ht
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ hs)
  change ‖w‖ < 3*p/4 at hw
  have hp : 0 < p := by linarith [norm_nonneg w]
  have h1 : |w i + p * (k i:ℝ)| ≤ ‖euclid w + shift p k‖ :=
    PiLp.norm_apply_le (euclid w + shift p k) i
  have h2 : |w i| ≤ ‖w‖ := norm_le_pi_norm w i
  have h3 : p ≤ |p * (k i:ℝ)| := by
    rw [abs_mul,abs_of_pos hp]; exact le_mul_of_one_le_right hp.le hi'
  have h4 := abs_sub (w i+p*(k i:ℝ)) (w i)
  rw [add_sub_cancel_left] at h4
  linarith

include hr ht in
lemma window_far {z : E3} (hz : p/4 < ‖z‖) :
    (D.shellIntegral hd hs : E3 → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
  rw [D.shell_value hd hs ht]
  apply D.P_support _ _ hs ht
  have h : ‖w‖ ≤ ‖euclid w‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun k => PiLp.norm_apply_le (euclid w) k
  exact hr.trans (mul_le_mul_of_nonneg_left ((le_of_lt hw).trans h) hs)

def windowK (D : DCutoff) (hd : 1 ≤ 2*Δ) (hs : 0 ≤ s) (ha : 0 < a) (α : ℝ) (b : R3) :=
  DD (truncated ha α b) (fun z => Δ * sigma ha α b z) (D.shellIntegral hd hs)

include hC hr ht hap in
lemma window_half (α : ℝ) (b : R3) (x y : E3) :
    cellWeight p x * cellWeight p y *
      (KK (truncated ha α b) (fun z => Δ * sigma ha α b z) C x : E3 → ℝ) y =
    (KK (truncated ha α b) (fun z => Δ * sigma ha α b z) (D.shellIntegral hd hs) x : E3 → ℝ) y := by
  by_cases hx : a/4 ≤ ‖euclid x‖
  · obtain ⟨he,hh⟩ := truncated_outside ha α b hx
    simp [Ward1.KK_apply,hh,he]
  have ht' : ‖x‖ < p/4 :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun k => PiLp.norm_apply_le (euclid x) k)).trans_lt (by linarith)
  rw [cell_small (by linarith : ‖x‖ < p/2),one_mul]
  by_cases hy : cellWeight p y = 0
  · have h : p/2 ≤ ‖y‖ := le_of_not_gt fun h => by
      have h' := cell_small h; rw [hy] at h'; exact zero_ne_one h'
    have h₁ : p/4 < ‖x-y‖ := by rw [norm_sub_rev]; linarith [norm_sub_norm_le y x]
    have e := window_far D hd hs ht hr h₁
    have e' (ν) : (pd ν (D.shellIntegral hd hs) : E3 → ℝ) (x-y) = 0 := by
      rw [pd_apply,e.fderiv_eq]; simp
    simp [hy,Ward1.KK_apply,e',e.eq_of_nhds]
  have hy' : cellWeight p y = 1 := by unfold cellWeight at hy ⊢; split <;> simp_all
  have e := window_cov D hd hs ht hC hr (z := x-y) (by linarith [norm_sub_le x y,cell_large hy])
  have e' (ν) : (pd ν C : E3 → ℝ) (x-y) = (pd ν (D.shellIntegral hd hs) : E3 → ℝ) (x-y) := by
    rw [pd_apply,pd_apply,e.fderiv_eq]
  simp [hy',Ward1.KK_apply,e',e.eq_of_nhds]

include hC hr ht hap in
theorem window_kernel (α : ℝ) (b : R3) (x y : E3) :
    cellWeight p x * cellWeight p y *
      DD (truncated ha α b) (fun z => Δ * sigma ha α b z) C x y =
      windowK D hd hs ha α b x y := by
  rw [DD,mul_add,window_half D hd hs ht ha hap hC hr,mul_comm (cellWeight p x),
    window_half D hd hs ht ha hap hC hr]
  rfl

end
end ConformalPhi4.Limit
