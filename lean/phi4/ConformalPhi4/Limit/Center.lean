import ConformalPhi4.Limit.Projection
import ConformalPhi4.Limit.Reality
import ConformalPhi4.WardOutput

/-! 零层中心标记。用已构造的 anchoredSpace，按单块权 L⁵ 归一化。
无源一步对实线性组合的等式不需对带源积分作微分。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume Tiling BMS Classical

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g μ C R : ℝ} {A : D.Dynamics P ε} {j : E3 → ℝ}

abbrev Center (A : D.Dynamics P ε) := A.V (origin 0)
def base (P : Plan N) := (P.L:ℝ)^5
lemma base_two (P : Plan N) : 2 ≤ base P :=
  (by norm_num : (2:ℝ) ≤ 65536^5).trans (pow_le_pow_left₀ (by norm_num) P.large _)
lemma base_pos (P : Plan N) : 0 < base P := lt_of_lt_of_le (by norm_num) (base_two P)

lemma center_poly (P : Plan N) (i : ℕ) : IsPoly P.L i {origin i} :=
  ⟨Step.conn_singleton _ _,fun _ h => (mem_singleton.mp h).symm ▸ rfl⟩

lemma center_cover (P : Plan N) : cover P.L {origin 0} = {origin 1} :=
  center_image P (center_poly P 0) (mem_singleton_self _) (by simp)

lemma center_next (P : Plan N) : nextRegion P.L {origin 0} = {origin 0} := by
  rw [nextRegion,center_cover,image_singleton]; rfl

lemma center_input (w : Center A) : Volume.Input A P.κ {origin 0} (A.representative w) := by
  have h := Anchored.spec w
  unfold Volume.Input values
  rw [Dynamics.rep_eq]
  exact ⟨center_poly P 0,⟨h.support,fun X hx => h.anchor X (fun h' => hx (singleton_subset_iff.mpr h')),
    h.regular⟩,h.field,h.star⟩

def normH (w : Center A) := Anchored.size w / base P

lemma normH_nonneg (w : Center A) : 0 ≤ normH w :=
  div_nonneg (apply_nonneg Anchored.size w) (base_pos _).le

lemma normH_add (w u : Center A) : normH (w+u) ≤ normH w + normH u := by
  unfold normH
  rw [← add_div]
  exact div_le_div_of_nonneg_right (map_add_le_add _ _ _) (base_pos _).le

lemma normH_smul (w : Center A) (r : ℝ) : normH (r • w) = |r| * normH w := by
  exact (congrArg (fun t : ℝ => t / base P) (map_smul_eq_mul Anchored.size r w)).trans
    (mul_div_assoc |r| (Anchored.size w) (base P))

lemma size_val (w : Center A) : large A 0 0 P.κ w.val = ENNReal.ofReal (normH w * base P) := by
  rw [normH,div_mul_cancel₀ _ (base_pos P).ne',Anchored.size_eq]; rfl

lemma center_of_input {k : Family A} (hk : Volume.Input A P.κ {origin 0} k) :
    ∃ w : Center A, w.val = values k :=
  ⟨⟨values k,hk.2.1.1,fun X h => hk.2.1.2.1 X (fun e => h (e (mem_singleton_self _))),
    hk.2.1.2.2,hk.2.2.1,hk.2.2.2⟩,rfl⟩

def step (A : D.Dynamics P ε) (g μ : ℝ) (n : ℕ) (j : E3 → ℝ) (w : Data A) :=
  relabelRemainder P.L 0 1 (oneMark A g μ n j w)

lemma step_exists {c : ℝ} (src : SourceEstimate D P ε R C) (sh : ShiftEstimate D P ε c)
    (hc : A.Critical g μ) (n : ℕ) (w : Center A) (hj : Located {origin 0} j) (ht : mass j ≤ R) :
    ∃ v : Center A, v.val = step A g μ n j w.val := by
  obtain ⟨k,hk,he⟩ := sourced_next src sh hc ((integral_nonneg (fun _ => abs_nonneg _)).trans ht)
    n (center_input w).enlarged hj ht
  rw [center_next] at hk
  obtain ⟨v,hv⟩ := center_of_input hk
  unfold values at he
  rw [Dynamics.rep_eq] at he
  exact ⟨v,hv.trans he⟩

lemma center_line (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ) (w : Center A) :
    ∃ (H : Family A) (T : StepLine A.J.M P.odd (A.input g μ n) H (A.representative w) (origin 0)),
      values H = A.bulkInput g μ n ∧ oneMark A g μ n 0 w.val = T.marked := by
  have hi := center_input w
  obtain ⟨H,hH,⟨T⟩⟩ := hc.step_line he n _ hi.2.1.1 hi.2.2.1 (Dynamics.rep_anchor w)
  have h := oneMark_zero hc T hH hi.2.1.1
  unfold values at h
  rw [Dynamics.rep_eq] at h
  exact ⟨H,T,hH,h⟩

set_option maxHeartbeats 900000 in
theorem step_linear (hc : A.Critical g μ) (he : P.A*ε ≤ 1) (n : ℕ)
    (x y : Center A) (r : ℝ) :
    step A g μ n 0 (x-r • y).val =
      step A g μ n 0 x.val - r • step A g μ n 0 y.val := by
  obtain ⟨H,T,hH,hT⟩ := center_line hc he n (x-r • y)
  obtain ⟨H₁,T₁,h₁,e₁⟩ := center_line hc he n x
  obtain ⟨H₂,T₂,h₂,e₂⟩ := center_line hc he n y
  have hlin := T.marked_linear T₁ T₂ A.local_est P.κp.le A.alpha_nonneg A.S.pos (hc.couplings he n)
    (h_positive A) (fun X φ => congrFun (congrFun (h₁.trans hH.symm) X) φ)
    (fun X φ => congrFun (congrFun (h₂.trans hH.symm) X) φ)
    (hc.bulk_finite he hH) (Dynamics.rep_field x) (Dynamics.rep_field y)
    (Dynamics.rep_anchor x) (Dynamics.rep_anchor y) (a := 1) (b := -(r:ℂ))
    (fun X φ => by
      simp only [← show ∀ z : Center A, ∀ X φ, z.val X φ = A.representative z X φ from
        fun z X φ => congrFun (congrFun (Dynamics.rep_eq z).symm X) φ]
      change x.val X φ - r • y.val X φ = _
      rw [Complex.real_smul]; ring)
  unfold step
  rw [hT,e₁,e₂]
  funext X φ
  simp only [relabelRemainder,Pi.sub_apply,Pi.smul_apply]
  split
  · rw [hlin,Complex.real_smul]; ring
  · simp

theorem step_change (src : SourceEstimate D P ε R C) (hc : A.Critical g μ)
    (n : ℕ) (w x y : Center A)
    (hx : x.val = step A g μ n j w.val) (hy : y.val = step A g μ n 0 w.val)
    (hj : Located {origin 0} j) (ht : mass j ≤ R) (hC : 0 ≤ C) :
    normH (x-y) ≤ C * mass j * normH w := by
  have h := src A g μ hc n _ (Or.inl rfl) _ _ (center_input w)
  unfold values at h
  rw [Dynamics.rep_eq] at h
  obtain ⟨hw,he,_⟩ := h j hj ht
  have hm : 0 ≤ mass j := integral_nonneg fun _ => abs_nonneg _
  have hv := (h 0 (located_zero _) (by simpa [mass] using hm.trans ht)).1
  let F := oneMark A g μ n j w.val - oneMark A g μ n 0 w.val
  have hr (X) (_ : IsPoly P.L 1 X) : ContDiff ℝ 9 (F X) :=
    ((hw.2.2 X).sub (hv.2.2 X)).fixed.smooth 0
  have eq : (x-y).val = relabelRemainder P.L 0 1 F := by
    change x.val-y.val = _
    rw [hx,hy]
    funext X φ
    simp only [F,step,relabelRemainder,Pi.sub_apply]
    split <;> simp
  have hb : large A 0 0 P.κ (x-y).val ≤ ENNReal.ofReal (C * mass j) * large A 0 0 P.κ w.val := by
    unfold large
    rw [eq,relabelRemainder_globalFieldNorm P.odd.pos _ _ _ hr]
    exact he.1
  rw [size_val,size_val,← ENNReal.ofReal_mul (by positivity),← mul_assoc] at hb
  exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (by positivity) (normH_nonneg w)) (base_pos P).le)).mp hb) (base_pos P)

end
end ConformalPhi4.Limit
