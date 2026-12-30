import ConformalPhi4.WardStretchBounds

/-! Two independent radii. First take the difference in the ordinary factors,
then recover the linear coefficient in the mark. -/
open Finset Filter
open scoped ENNReal
namespace ConformalPhi4.BMS
noncomputable section
open Tiling

variable {σ L i : ℕ} {hσ : 2 ≤ σ} {X : Finset Blk}

private lemma sharp_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (p : Seminorm ℝ E) (A B V : E [×j]→L[ℝ] ℂ) (z : ℂ)
    (h : z • V = A - B) :
    ENNReal.ofReal ‖z‖ * sharp p V ≤ sharp p A + sharp p B := by
  unfold sharp
  rw [ENNReal.mul_iSup]
  refine iSup_le fun u => ?_
  let m := fun k => (u k).val
  have he' : z * V m = A m - B m := congrArg (fun D : E [×j]→L[ℝ] ℂ => D m) h
  change ENNReal.ofReal ‖z‖ * ENNReal.ofReal ‖V m‖ ≤ _
  rw [← ENNReal.ofReal_mul (norm_nonneg _),← norm_mul,he']
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (sharp_eval_le (p := p) A m (fun k => (u k).property))
    (sharp_eval_le (p := p) B m (fun k => (u k).property))

lemma norm_scaled_difference {f g v : Field σ hσ X → ℂ} (h : ℝ) (z : ℂ)
    (hf : ContDiff ℝ 9 f) (hg : ContDiff ℝ 9 g) (hv : ContDiff ℝ 9 v)
    (he : ∀ x, f x - g x = z * v x) (x : Field σ hσ X) :
    ENNReal.ofReal ‖z‖ * fieldJet h v x ≤ fieldJet h f x + fieldJet h g x := by
  have hfg : f-g = fun y => z • v y := funext he
  unfold fieldJet activityJet
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ 9 := Nat.le_of_lt_succ (mem_range.mp hj)
  have hs (a : Field σ hσ X → ℂ) (ha : ContDiff ℝ 9 a) : ContDiffAt ℝ j a x :=
    (ha.of_le (by exact_mod_cast hj')).contDiffAt
  have hd := iteratedFDeriv_sub_apply (hs f hf) (hs g hg)
  rw [hfg,iteratedFDeriv_const_smul_apply' (a := z) (hs v hv)] at hd
  rw [mul_left_comm,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact sharp_difference _ _ _ _ z hd

def localCost (h : ℝ) (q : Option ℝ) (f : Field σ hσ X → ℂ) : ℝ≥0∞ :=
  match q with
  | none => zeroFieldNorm h f
  | some κ => fieldNorm h κ f

def globalCost (L i : ℕ) (p h : ℝ) (q : Option ℝ) (F : RemainderData σ hσ) :=
  polymerNorm L i p fun X => localCost h q (F X)

theorem global_scaled_difference {F G V : RemainderData σ hσ} (p h : ℝ) (q : Option ℝ)
    (z : ℂ) (hf : ∀ X, IsPoly L i X → ContDiff ℝ 9 (F X))
    (hg : ∀ X, IsPoly L i X → ContDiff ℝ 9 (G X))
    (hv : ∀ X, IsPoly L i X → ContDiff ℝ 9 (V X))
    (he : ∀ X, IsPoly L i X → ∀ x, F X x - G X x = z * V X x) :
    ENNReal.ofReal ‖z‖ * globalCost L i p h q V ≤
      globalCost L i p h q F + globalCost L i p h q G := by
  unfold globalCost
  rw [← polymerNorm_mul]
  refine le_trans (polymerNorm_mono_poly ?_) (polymerNorm_add_le _ _ _ _ _)
  intro X hx
  have hh := norm_scaled_difference h z (hf X hx) (hg X hx) (hv X hx) (he X hx)
  cases q with
  | none => exact hh 0
  | some κ =>
    simp only [Pi.add_apply,localCost,fieldNorm,ENNReal.mul_iSup]
    refine iSup_le fun φ => ?_
    rw [div_eq_mul_inv,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hh φ) zero_le).trans ?_
    rw [add_mul,← div_eq_mul_inv,← div_eq_mul_inv]
    exact add_le_add (le_iSup (fun x => fieldJet h (F X) x / ENNReal.ofReal (largeReg κ x)) φ)
      (le_iSup (fun x => fieldJet h (G X) x / ENNReal.ofReal (largeReg κ x)) φ)

theorem double_disk {F : ℂ → ℂ → RemainderData σ hσ}
    {p h d B : ℝ} {q : Option ℝ} {r b : ℝ≥0∞}
    (hd : 0 < d) (hd' : d ≤ 1/2) (hB : 0 ≤ B) (hr : r ≠ ⊤) (hb : b ≠ ⊤)
    (hj : ∀ z, JetLine L i d (fun τ => F τ z))
    (ha : ∀ z X, IsPoly L i X → ∀ x,
      F 1 z X x - F 0 z X x - (F 1 0 X x - F 0 0 X x) =
        z * (F 1 1 X x - F 0 1 X x - (F 1 0 X x - F 0 0 X x)))
    (hh : ∀ z : ℂ, ENNReal.ofReal ‖z‖ * b ≤ r → ∀ τ ∈ lineDisk d,
      globalCost L i p h q (F τ z) ≤ ENNReal.ofReal B) :
    r * globalCost L i p h q ((F 1 1 - F 0 1) - (F 1 0 - F 0 0)) ≤
      ENNReal.ofReal (8 * B * d) * b := by
  let G := fun z => F 1 z - F 0 z
  have hs (z X) (hx : IsPoly L i X) : ContDiff ℝ 9 (G z X) :=
    ((hj z).right X hx).sub ((hj z).left X hx)
  have hg (z : ℂ) (hz : ENNReal.ofReal ‖z‖ * b ≤ r) :
      globalCost L i p h q (G z) ≤ ENNReal.ofReal (4*B*d) := by
    refine le_trans ?_ (probe_bound hd hd' hB (hh z hz))
    cases q with
    | none => exact ((hj z).weighted p 1 0 h ENNReal.one_ne_top).2
    | some κ =>
      have h₁ := ((hj z).weighted p h κ 1 ENNReal.one_ne_top).1
      simp only [one_mul] at h₁
      exact h₁
  refine scale_from_disks hb hr ENNReal.ofReal_ne_top fun z hz => ?_
  have h₁ := global_scaled_difference (V := G 1 - G 0) p h q z (hs z) (hs 0)
    (fun X hx => (hs 1 X hx).sub (hs 0 X hx)) (ha z)
  refine h₁.trans ((add_le_add (hg z hz) (hg 0 (by simp))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end
end ConformalPhi4.BMS
