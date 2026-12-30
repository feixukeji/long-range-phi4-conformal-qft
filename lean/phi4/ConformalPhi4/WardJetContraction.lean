import ConformalPhi4.WardProjectionJet

/-! A mixed-direction contraction criterion. The degree-one bound can
use a different remainder for each direction in the unit ball. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℂ} {j n : ℕ}
  {p : Seminorm ℝ F} {q : Seminorm ℝ E} {T : E →L[ℝ] F} {b : ℝ}

def Gain (p : Seminorm ℝ F) (q : Seminorm ℝ E) (T : E →L[ℝ] F) (f : F → ℂ)
    (b : ℝ) (j : ℕ) : Prop :=
  ∀ v : Fin j → E, (∀ i, q (v i) ≤ 1) →
    ENNReal.ofReal ‖iteratedFDeriv ℝ j f 0 (fun i => T (v i))‖ ≤
      ENNReal.ofReal b * sharp p (iteratedFDeriv ℝ j f 0)

lemma Gain.bound (hc : Gain p q T f b j) :
    sharp q ((iteratedFDeriv ℝ j f 0).compContinuousLinearMap (fun _ => T)) ≤
      ENNReal.ofReal b * sharp p (iteratedFDeriv ℝ j f 0) := by
  refine iSup_le fun u => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact hc (fun i => (u i).val) (fun i => (u i).property)

theorem jet_contract (hf : ContDiff ℝ 9 f) (hg : ∀ j ≤ 9, Gain p q T f b j) (h : ℝ) :
    activityJet q h (f ∘ T) 0 ≤ ENNReal.ofReal b * activityJet p h f 0 := by
  unfold activityJet
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [T.iteratedFDeriv_comp_right hf 0 (by exact_mod_cast hj'),map_zero,
    mul_left_comm (ENNReal.ofReal b)]
  exact mul_le_mul_of_nonneg_left (hg j hj').bound zero_le

lemma high_gain (hs : 0 < s) (hs' : s ≤ 1) (hc : ∀ v, q v ≤ 1 → p (T v) ≤ s)
    (hn : n ≤ j) (hb : s^n ≤ b) : Gain p q T f b j := by
  intro v hv
  have hu := sharp_scale p (iteratedFDeriv ℝ j f 0) (r := fun _ => s)
    (fun _ => hs) _ (fun i => hc _ (hv i))
  rw [prod_const,card_univ,Fintype.card_fin] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    ((pow_le_pow_of_le_one hs.le hs' hn).trans hb)) zero_le)

lemma parity_zero (hf : ContDiff ℝ 9 f) (hj : j ≤ 9)
    (he : ∀ x, f (-x) = - ((-1:ℝ)^j) • f x) :
    iteratedFDeriv ℝ j f 0 = 0 := by
  let S := -(ContinuousLinearMap.id ℝ F)
  have h := S.iteratedFDeriv_comp_right hf (0:F) (by exact_mod_cast hj : (j:WithTop ℕ∞) ≤ 9)
  have heq : f ∘ S = fun x => - ((-1:ℝ)^j) • f x := funext he
  rw [heq,map_zero,iteratedFDeriv_const_smul_apply'
    (hf.of_le (by exact_mod_cast hj : (j:WithTop ℕ∞) ≤ 9)).contDiffAt] at h
  refine ContinuousMultilinearMap.ext fun v => ?_
  have hu := congrArg (fun D : F [×j]→L[ℝ] ℂ => D v) h
  have hm : (fun i => S (v i)) = fun i => (-1:ℝ) • v i := by simp [S]
  change - ((-1:ℝ)^j) • (iteratedFDeriv ℝ j f 0 v) = iteratedFDeriv ℝ j f 0 (fun i => S (v i)) at hu
  rw [hm,ContinuousMultilinearMap.map_smul_univ,prod_const,card_univ,Fintype.card_fin,neg_smul] at hu
  exact (smul_eq_zero.mp (neg_eq_self.mp hu)).resolve_left (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))

lemma gain_zero (hz : iteratedFDeriv ℝ j f 0 = 0) : Gain p q T f b j := by
  intro v _
  rw [hz]; simp

lemma gain_linear (hb : 0 < b) (hc : ∀ v, q v ≤ 1 → ∃ r,
    p r ≤ b ∧ fderiv ℝ f 0 (T v) = fderiv ℝ f 0 r) : Gain p q T f b 1 := by
  intro v hv
  obtain ⟨r,hr,he⟩ := hc (v 0) (hv 0)
  have hu := sharp_scale p (iteratedFDeriv ℝ 1 f 0) (r := fun _ => b)
    (fun _ => hb) (fun _ => r) (fun _ => hr)
  rw [iteratedFDeriv_one_apply,he]
  simpa only [prod_const,card_univ,Fintype.card_fin,pow_one,iteratedFDeriv_one_apply] using hu

theorem odd_gain (hf : ContDiff ℝ 9 f) (ho : ∀ x, f (-x) = -f x)
    (hs : 0 < s) (hs' : s ≤ 1) (hc : ∀ v, q v ≤ 1 → p (T v) ≤ s)
    (hb : s^3 ≤ b)
    (hl : ∀ v, q v ≤ 1 → ∃ r, p r ≤ b ∧ fderiv ℝ f 0 (T v) = fderiv ℝ f 0 r)
    (j : ℕ) (hj : j ≤ 9) : Gain p q T f b j := by
  by_cases hn : 3 ≤ j
  · exact high_gain hs hs' hc hn hb
  by_cases he : j = 1
  · subst j; exact gain_linear ((pow_pos hs _).trans_le hb) hl
  refine gain_zero (parity_zero hf hj fun x => ?_)
  rcases (by omega : j = 0 ∨ j = 2) with rfl|rfl <;> norm_num [ho]

end
end ConformalPhi4.BMS.Projection
