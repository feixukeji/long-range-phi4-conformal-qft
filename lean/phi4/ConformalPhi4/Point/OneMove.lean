import ConformalPhi4.Point.Removal

/-! 单个标记移动的估计在构型空间上给出等度连续。
每次只改一个坐标，所有过渡构型都保持定量的最小间距。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.Point
noncomputable section
open Flow.FC
set_option maxHeartbeats 1800000
variable {n : ℕ} {Δ C α : ℝ} {x y : Fin n → R3}

lemma other_nonempty (hn : 2 ≤ n) (i : Fin n) : (univ.erase i).Nonempty := by
  rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega

lemma near_chosen (hn : 2 ≤ n) (x : Fin n → R3) (i : Fin n) :
    ∃ j, j ≠ i ∧ neighborDistance hn x i = ‖x i - x j‖ := by
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' (other_nonempty hn i) (fun j => ‖x i-x j‖)
  exact ⟨j,(mem_erase.mp hj).1,he⟩

lemma near_le (hn : 2 ≤ n) (x : Fin n → R3) {i j : Fin n} (hj : j ≠ i) :
    neighborDistance hn x i ≤ ‖x i-x j‖ :=
  inf'_le (fun k => ‖x i - x k‖) (mem_erase.mpr ⟨hj,mem_univ _⟩)

lemma near_pos (hn : 2 ≤ n) (hx : x ∈ Conf (Fin n) R3) (i : Fin n) :
    0 < neighborDistance hn x i := by
  obtain ⟨j,hj,he⟩ := near_chosen hn x i
  rw [he]
  exact norm_sub_pos_iff.mpr (fun e => hj (hx e.symm))

def OneMove (hn : 2 ≤ n) (Δ C α : ℝ) (T : (Fin n → R3) → ℝ) :=
  ∀ x ∈ Conf (Fin n) R3, ∀ y (i : Fin n), (∀ j, j ≠ i → y j = x j) →
    4 * ‖x i-y i‖ < neighborDistance hn x i →
    |T x-T y| ≤ densityBound hn Δ C x * (‖x i-y i‖ / neighborDistance hn x i)^α

lemma spaced_ball (hn : 2 ≤ n) (hx : x ∈ Conf (Fin n) R3) :
    ∃ r > (0:ℝ), ∀ y : Fin n → R3, (∀ i, ‖x i-y i‖ ≤ r) →
      y ∈ Conf (Fin n) R3 ∧ ∀ i, 4*r ≤ neighborDistance hn y i := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (neighborDistance hn x) univ_nonempty
  let r := neighborDistance hn x a / 6
  have hr : 0 < r := div_pos (near_pos hn hx a) (by norm_num)
  refine ⟨r,hr,fun y hy => ?_⟩
  have h (i j : Fin n) (hij : j ≠ i) : 4*r ≤ ‖y i-y j‖ := by
    have h₁ := (ha i (mem_univ _)).trans (near_le hn x hij)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (x i) (y i) (x j)
    have h₃ := norm_sub_le_norm_sub_add_norm_sub (y i) (y j) (x j)
    rw [norm_sub_rev (y j)] at h₃
    unfold r at *
    linarith only [h₁,h₂,h₃,hy i,hy j]
  refine ⟨fun i j he => by_contra fun hne => ?_,fun i => ?_⟩
  · have hs := h j i hne
    rw [he,sub_self,norm_zero] at hs
    linarith
  obtain ⟨j,hj,hv⟩ := near_chosen hn y i
  rw [hv]; exact h i j hj

lemma path_modulus (hn : 2 ≤ n) (hΔ : 0 ≤ Δ) (hC : 0 ≤ C) (hα : 0 < α)
    {T : (Fin n → R3) → ℝ} (ht : OneMove hn Δ C α T)
    {r : ℝ} (hr : 0 < r) (hs : ∀ z : Fin n → R3, (∀ i, ‖x i-z i‖ ≤ r) →
      z ∈ Conf (Fin n) R3 ∧ ∀ i, 4*r ≤ neighborDistance hn z i)
    (hy : dist y x < r) :
    |T x-T y| ≤ n * (C * ((4*r)^(-Δ))^n * (dist y x / (4*r))^α) := by
  let z := fun (S : Finset (Fin n)) i => if i ∈ S then y i else x i
  have hi (i) : ‖x i - y i‖ ≤ dist y x := by
    rw [norm_sub_rev,← dist_eq_norm]
    exact dist_le_pi_dist _ _ i
  have hc (S : Finset (Fin n)) := hs (z S) (fun i => by
    unfold z
    split
    · exact (hi i).trans hy.le
    simpa using hr.le)
  let K := C * ((4*r)^(-Δ))^n * (dist y x / (4*r))^α
  have hb (S : Finset (Fin n)) (i) (hiS : i ∉ S) :
      |T (z S)-T (z (insert i S))| ≤ K := by
    have he (j) (hj : j ≠ i) : z (insert i S) j = z S j := by simp [z,hj]
    have he' : ‖z S i - z (insert i S) i‖ = ‖x i-y i‖ := by simp [z,hiS]
    have h := (hc S).2
    have hd (i) := lt_of_lt_of_le (by positivity : 0 < 4*r) (h i)
    have hm : 4 * ‖z S i-z (insert i S) i‖ < neighborDistance hn (z S) i := by
      rw [he']; linarith only [hi i,hy,h i]
    refine (ht _ (hc S).1 _ i he hm).trans ?_
    rw [he']
    unfold K densityBound
    have hp : (∏ j, neighborDistance hn (z S) j ^ (-Δ)) ≤ ((4*r)^(-Δ))^n := by
      simpa using prod_le_prod (s := univ)
        (f := fun j => neighborDistance hn (z S) j ^ (-Δ)) (g := fun _ => (4*r)^(-Δ))
        (fun j _ => Real.rpow_nonneg (hd j).le _)
        (fun j _ => Real.rpow_le_rpow_of_nonpos (by positivity) (h j) (neg_nonpos.mpr hΔ))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp hC)
      (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (hd i).le)
        ((div_le_div_of_nonneg_right (hi i) (hd i).le).trans
          (div_le_div_of_nonneg_left dist_nonneg (by positivity) (h i))) hα.le)
      (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (hd i).le) _) (by positivity)
  have hv (S : Finset (Fin n)) : |T x - T (z S)| ≤ S.card * K := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert i S hiS ih =>
      rw [card_insert_of_notMem hiS,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_sub_le _ (T (z S)) _).trans (add_le_add ih (hb S i hiS))
  simpa [z] using hv univ

theorem equicontinuous_of_move (hn : 2 ≤ n) (hΔ : 0 ≤ Δ) (hC : 0 ≤ C) (hα : 0 < α)
    {T : ℕ → (Fin n → R3) → ℝ} (ht : ∀ k, OneMove hn Δ C α (T k)) :
    EquicontinuousOn T (Conf (Fin n) R3) := by
  refine (equicontinuous_restrict_iff T).mp (fun x => Metric.equicontinuousAt_iff.mpr ?_)
  intro e he
  obtain ⟨r,hr,hs⟩ := spaced_ball hn x.property
  let p := fun d : ℝ => n * (C * ((4*r)^(-Δ))^n * (d / (4*r))^α)
  have hp : ContinuousAt p 0 := continuousAt_const.mul (continuousAt_const.mul
    ((continuousAt_id.div_const _).rpow_const (Or.inr hα.le)))
  have h : ∀ᶠ d in 𝓝 (0:ℝ), p d < e :=
    hp.eventually_lt_const (by simpa [p,Real.zero_rpow hα.ne'] using he)
  obtain ⟨s,hs',h₀⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min r s,lt_min hr hs',fun y hy k => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy
  have h₃ : p (dist y.val x.val) < e :=
    h₀ (Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]; exact h₂))
  change dist (T k x.val) (T k y.val) < e
  rw [Real.dist_eq]
  exact (path_modulus hn hΔ hC hα (ht k) hr hs h₁).trans_lt h₃

end
end ConformalPhi4.Point
