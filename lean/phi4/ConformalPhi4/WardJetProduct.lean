import ConformalPhi4.WardActivityExtraction

/-! The mixed-direction Leibniz estimate and submultiplicativity of the full jet. -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Seminorm ℝ E} {n : ℕ} {f g : E → ℂ}

def jetCoeff (p : Seminorm ℝ E) (f : E → ℂ) (x : E) (i : ℕ) :=
  sharp p (iteratedFDeriv ℝ i f x)

private def dslot (f : E → ℂ) (v : E) (x : E) := fderiv ℝ f x v

private lemma slot_smooth (hf : ContDiff ℝ (n+1 : ℕ) f) (v : E) :
    ContDiff ℝ n (dslot f v) :=
  (hf.fderiv_right (by simp : (n : WithTop ℕ∞)+1 ≤ _)).clm_apply contDiff_const

private lemma slot_eq (hf : ContDiff ℝ (n+1 : ℕ) f) (v : E) (x : E)
    {j : ℕ} (hj : j ≤ n) (m : Fin j → E) :
    iteratedFDeriv ℝ j (dslot f v) x m =
      iteratedFDeriv ℝ (j+1) f x (Fin.snoc (α := fun _ => E) m v) := by
  let T := ContinuousLinearMap.apply ℝ ℂ v
  change iteratedFDeriv ℝ j (T ∘ fderiv ℝ f) x m = _
  have hd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [T.iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast hj),
    iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  rfl

private lemma slot_le (hf : ContDiff ℝ (n+1 : ℕ) f) {v : E} (hv : p v ≤ 1)
    (x : E) {j : ℕ} (hj : j ≤ n) : jetCoeff p (dslot f v) x j ≤ jetCoeff p f x (j+1) := by
  refine iSup_le fun m => ?_
  rw [slot_eq hf v x hj]
  apply sharp_eval_le
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  exact ⟨fun i => (m i).property,hv⟩

lemma jetCoeff_mul_le (p : Seminorm ℝ E) (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (x : E) : jetCoeff p (fun y => f y * g y) x n ≤
      ∑ j ∈ range (n+1), n.choose j * (jetCoeff p f x j * jetCoeff p g x (n-j)) := by
  induction n generalizing f g with
  | zero =>
    simp only [zero_add,sum_range_one,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
    refine iSup_le fun u => ?_
    rw [iteratedFDeriv_zero_apply,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    have h (k : E → ℂ) : ENNReal.ofReal ‖k x‖ ≤ jetCoeff p k x 0 := by
      simpa only [jetCoeff,iteratedFDeriv_zero_apply] using
        sharp_eval_le (p := p) (iteratedFDeriv ℝ 0 k x) (fun _ => 0) (fun i => Fin.elim0 i)
    exact mul_le_mul (h f) (h g) zero_le zero_le
  | succ n ih =>
    rw [sum_choose_succ_mul (fun i j => jetCoeff p f x i * jetCoeff p g x j)]
    refine iSup_le fun u => ?_
    let m := fun i => (u i).val
    let v := m (Fin.last n)
    have hv : p v ≤ 1 := (u _).property
    have hf' : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hg' : ContDiff ℝ n g := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have he : dslot (fun y => f y * g y) v =
        fun y => f y * dslot g v y + dslot f v y * g y := by
      funext y
      change fderiv ℝ (f*g) y v = _
      rw [fderiv_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
      change f y * dslot g v y + g y * dslot f v y = _
      rw [mul_comm (g y)]
    have he' := slot_eq (hf.mul hg) v x (le_refl n) (Fin.init m)
    unfold v at he'
    rw [Fin.snoc_init_self] at he'
    rw [← he',he,fun_iteratedFDeriv_add_apply (hf'.mul (slot_smooth hg v)).contDiffAt
      ((slot_smooth hf v).mul hg').contDiffAt,add_apply]
    have hu (i) : p ((Fin.init m) i) ≤ 1 := (u i.castSucc).property
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine add_le_add (((sharp_eval_le _ _ hu).trans (ih hf' (slot_smooth hg v))).trans ?_)
      (((sharp_eval_le _ _ hu).trans (ih (slot_smooth hf v) hg')).trans ?_)
    · refine sum_le_sum fun j hj => ?_
      rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (slot_le hg hv x (Nat.sub_le _ _)) zero_le) zero_le
    · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (slot_le hf hv x (Nat.le_of_lt_succ (mem_range.mp hj))) zero_le) zero_le

lemma jetCost_mul {i j : ℕ} (hij : i ≤ j) {h : ℝ} (hh : 0 ≤ h) :
    ENNReal.ofReal (h^j / j.factorial) * j.choose i =
      ENNReal.ofReal (h^i / i.factorial) * ENNReal.ofReal (h^(j-i) / (j-i).factorial) := by
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have ht : (j.factorial:ℝ) = j.choose i * (i.factorial:ℝ) * ((j-i).factorial:ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hij).symm
  rw [div_mul_eq_mul_div,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hij,
    div_eq_div_iff (by positivity) (by positivity),ht]
  ring

theorem activityJet_mul_le (p : Seminorm ℝ E) {h : ℝ} (hh : 0 ≤ h) (hf : ContDiff ℝ 9 f)
    (hg : ContDiff ℝ 9 g) (x : E) :
    activityJet p h (fun y => f y * g y) x ≤ activityJet p h f x * activityJet p h g x := by
  let a := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff p f x i
  let b := fun i : ℕ => ENNReal.ofReal (h^i / i.factorial) * jetCoeff p g x i
  refine le_trans (b := ∑ j ∈ range 10, ∑ i ∈ range (j+1), a i * b (j-i)) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (mul_le_mul_of_nonneg_left (jetCoeff_mul_le (n := j) p (hf.of_le (by exact_mod_cast hj'))
      (hg.of_le (by exact_mod_cast hj')) x) zero_le).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,jetCost_mul (Nat.le_of_lt_succ (mem_range.mp hi)) hh]
    unfold a b
    exact mul_mul_mul_comm _ _ _ _
  · rw [sum_range_diag_flip 10 (fun i j => a i * b j)]
    unfold activityJet
    rw [sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))

theorem fieldJet_mul_le {σ : ℕ} {hσ : 2 ≤ σ} {X : Finset Tiling.Blk}
    {f g : Field σ hσ X → ℂ} (hf : Regular f) (hg : Regular g) {h : ℝ} (hh : 0 ≤ h)
    (x : Field σ hσ X) : fieldJet h (fun y => f y * g y) x ≤ fieldJet h f x * fieldJet h g x := by
  obtain ⟨A,rfl⟩ := hf
  obtain ⟨B,rfl⟩ := hg
  exact activityJet_mul_le _ hh A.smooth B.smooth x

end
end ConformalPhi4.BMS
