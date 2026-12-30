import ConformalPhi4.Point.MovingContact

/-! 在 m = 0 直接以平移后的孔洞和测量移动标记。 -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
noncomputable section
open BMS Tiling Classical Volume EndPoint FSp Initial
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff}
  {ε g m C B R M a : ℝ} {A : D.Dynamics P ε} {U : PairPlan P} {n r : ℕ}
  {F : Frame A g m C B} {X : Finset Blk} {y : Blk} {z : E3}
  {u v : Data A} {f : Test} {x : R3}
  (G : F.Context U) (hf : TestAt x R M f) (hr : R+2 ≤ (r:ℝ))

def endCost (D : DCutoff) (P : Plan N) (M : ℝ) (r : ℕ) :=
  jetPrice D P M * (1 + P.starCost * shiftCost D P.κ M r)

lemma endCost_pos (D : DCutoff) (P : Plan N) (hM : 0 ≤ M) (r : ℕ) :
    0 < endCost D P M r := by
  have := starCost_nn P
  have := jetPrice_pos P D hM
  have : 0 < shiftCost D P.κ M r := Real.exp_pos _
  unfold endCost; positivity

def endTerm (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Test) (u : Data A) (Y : Finset Blk) :=
  translate A (offset A n f) u Y 0 * hole A g m n Y

def endRead (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ) (f : Test) (u : Data A) :=
  ∑' Y, endTerm A g m n f u Y

include hf hr in
lemma Budget.end_cost (h : Budget A X u a) (n : ℕ) :
    Volume.star A 0 0 (translate A (offset A n f) u) ≤
      ENNReal.ofReal (endCost D P M r * a) := by
  let W := mixed A 0 P.κ u
  let b := shiftCost D P.κ M r
  have hp : 0 < b := Real.exp_pos _
  have hq := jetPrice_pos P D hf.2.1
  have hps := starCost_nn P
  have hε := A.S.small.range.1
  have hε₁ := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hsmall : ε^(9/4:ℝ) ≤ ε^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hbase : ENNReal.ofReal (P.starCost * ε^(9/4:ℝ) * b) * Volume.large A 0 0 P.κ u ≤
      ENNReal.ofReal (P.starCost*b) * W := by
    rw [mul_right_comm P.starCost,ENNReal.ofReal_mul (mul_nonneg hps hp.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal hsmall) zero_le).trans (le_max_right _ _)) zero_le
  rw [ENNReal.ofReal_mul (endCost_pos D P hf.2.1 r).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mixed_le zero_le)
  rw [endCost,ENNReal.ofReal_mul hq.le,ENNReal.ofReal_add zero_le_one
    (mul_nonneg hps hp.le),ENNReal.ofReal_one,mul_assoc,add_mul,one_mul]
  exact (translate_star hf hr h.mark h.finite.1 h.finite.2 n 0).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) hbase) zero_le)

include G hf hr in
theorem Budget.end_read (h : Budget A X u a) (n : ℕ) :
    Summable (endTerm A g m n f u) ∧ ‖endRead A g m n f u‖ ≤ endCost D P M r * a := by
  obtain ⟨y,hy⟩ := h.region.1.1
  have hm := shift_support h.mark (offset A n f)
  exact terminal_error (G.links.input.bound n) (h.region.2 _ hy) hm.1
    (fun Y hn => hm.2.1 Y (fun e => hn (e hy)))
    (mul_nonneg (endCost_pos D P hf.2.1 r).le h.nn) (h.end_cost hf hr n)

include G hf hr in
theorem Stripped.end_gap (h : Stripped A X u v a) (n : ℕ) :
    ‖endRead A g m n f u - v X (restrictSmooth A.S.rg.σ A.S.rg.hσ X
      (offset A n f)) * hole A g m n X‖ ≤
      endCost D P M r * (attachRate P * a * ε^(1/2:ℝ)) := by
  obtain ⟨h₁,h₂⟩ := h.error.end_read G hf hr n
  have h₃ := (h.full.end_read G hf hr n).1
  have he : endRead A g m n f u - endRead A g m n f (u-v) =
      v X (restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)) * hole A g m n X := by
    rw [endRead,endRead,← h₃.tsum_sub h₁,tsum_eq_single X]
    · simp only [endTerm,translate,Pi.sub_apply,sub_mul,sub_sub_cancel,zero_add]
    intro Y hY
    simp only [endTerm,translate,Pi.sub_apply,h.off _ hY,sub_zero,sub_self]
  rw [← he,sub_sub_cancel]
  exact h₂

variable (hx : y ∈ boxAt x r)

include G hf hr hx in
lemma site_read (s : LinearSite A g m n y z) :
    let h := (offset A n f:E3 → ℝ) z
    let den := endRead A g m n f (unitMark A g m n (boxAt x r))
    let num := endRead A g m n f (contact A g m n (boxAt x r) s.mark.val)
    ‖num - (h:ℂ)*den‖ ≤
      endCost D P M r * (attachRate P * fillPrice P (blocks r)) *
        (readPrice P .linear + |h|) * ε^(1/2:ℝ) := by
  intro h den num
  let X := boxAt x r
  have hX := boxAt_poly P.odd.pos x r
  let ψ := restrictSmooth A.S.rg.σ A.S.rg.hσ X (offset A n f)
  let Z := baseUnit A g m n X X ψ * hole A g m n X
  have h₁ := (strip_linear (F := F) hX hx s).end_gap G hf hr n
  have h₂ := (strip_unit (F := F) hX n).end_gap G hf hr n
  have he : siteBase A g m n X s.mark X ψ = (h:ℂ)*baseUnit A g m n X X ψ := by
    rw [site_value hx s,Wick.evaluate,trace_restrictSmooth _ _ _ s.inside,
      show (zeroIndex 2).val = 0 from rfl,pa_zero]
  rw [he,mul_assoc (h:ℂ)] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub num ((h:ℂ)*Z) ((h:ℂ)*den)).trans ?_
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev Z den]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg h))).trans ?_
  have hp := (endCost_pos D P hf.2.1 r).le
  have ha := (attachRate_pos P).le
  have hw := (readPrice_pos P .linear).le
  have hu := A.S.small.range.1
  refine le_trans (le_of_eq (by ring :
    endCost D P M r * (attachRate P * (fillPrice P X * readPrice P .linear) * ε^(1/2:ℝ)) +
      |h| * (endCost D P M r * (attachRate P * fillPrice P X * ε^(1/2:ℝ))) =
    endCost D P M r * (attachRate P * fillPrice P X) *
      (readPrice P .linear + |h|) * ε^(1/2:ℝ))) ?_
  gcongr
  exact fill_box P x r

end
end ConformalPhi4.Flow.FC.DCutoff.Dynamics.Frame
