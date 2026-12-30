import ConformalPhi4.WardCorner

/-! The shift estimate in the volume interface, including the smaller
regulator after one step. The estimates also hold at weight ten. -/
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling Polymer Classical
set_option maxHeartbeats 900000

variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {D : DCutoff} {ε : ℝ}
  {A : D.Dynamics P ε} {g m : ℝ} {n : ℕ} {k K : Family A} {y : Blk} {B : Finset Blk}
open Dynamics
variable {K₂ C E CL G : ℝ}

def fieldPrice (C : ℝ) := 4096^8 + C
def starPrice (K₂ E : ℝ) := 4096^8 * K₂ + E

def ShiftReady (D : DCutoff) (P : Plan N) (K₂ C E ε : ℝ) : Prop :=
  (4096:ℝ)^9 ≤ P.L ∧ 0 < K₂ ∧ 0 < C ∧ 0 < E ∧ P.A*ε ≤ 1 ∧ D.DoubleFieldBound P ε C ∧
    D.DoubleStarBound P 10 ε E ∧
    ∀ A : D.Dynamics P ε, ∃ CL G, A.OnShell (2*P.κ) K₂ CL G (10+4)

theorem shift_ready (D : DCutoff) (hl : (4096:ℝ)^9 ≤ P.L) (hp : P.atWeight 10)
    (h₂ : 0 < K₂) (hq : P.doubleAt (10+4) K₂) :
    ∃ C > 0, ∃ E > 0, ∀ᶠ ε in 𝓝[>] 0, ShiftReady D P K₂ C E ε := by
  obtain ⟨C,hC,hf⟩ := double_field_bound D hl hp hq
  obtain ⟨E,hE,hs⟩ := double_star_bound D hp h₂ hq
  obtain ⟨CL,_,_,_,_,_,_,_,e,he,h⟩ := hq
  refine ⟨C,hC,E,hE,?_⟩
  filter_upwards [hf,hs,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he),
    eventually_power_le P.A one_pos (by norm_num : (0:ℝ) < 1)] with ε h₁ h₂' hε ha
  refine ⟨hl,h₂,hC,hE,by simpa using ha,h₁,h₂',fun A => ?_⟩
  obtain ⟨⟨G,hG⟩,_⟩ := h ε ⟨A.S.small.range.1,hε⟩ _ A.S.range A.J.D A.J.M
  exact ⟨CL,G,hG⟩

lemma combine_bound {u v w z : ℝ≥0∞} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ b) (h : u ≤ v+w) (hv : v ≤ ENNReal.ofReal a*z) (hw : w ≤ ENNReal.ofReal c*z) :
    u ≤ ENNReal.ofReal (a+b)*z := by
  rw [ENNReal.ofReal_add ha hb,add_mul]
  exact h.trans (add_le_add hv (hw.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hc) zero_le)))

theorem ShiftReady.full (R : ShiftReady D P K₂ C E ε) (H : A.Critical g m)
    (n : ℕ) (v : A.W (2*P.κ) y)
    (T : StepLine A.J.M P.odd (A.input g m n) K (rep v) y)
    (hK : values K = A.bulkInput g m n) {q : ℝ} (hq : q ≤ 10) :
    let a := large A 0 0 (2*P.κ) v.val
    let s := star A 0 0 v.val
    large A 1 q P.κ T.marked ≤ ENNReal.ofReal (fieldPrice C) * a ∧
    star A 1 q T.marked ≤ ENNReal.ofReal (starPrice K₂ E) *
      (s + ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * a) := by
  intro a s
  obtain ⟨hl,h₂,hC,hE,he,hf,hs,hL⟩ := R
  obtain ⟨CL,G,hG⟩ := hL A
  have ha : P.κ ≤ 2*P.κ := by linarith [P.κp]
  have hk := P.κp.le.trans ha
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hd : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith
  have ht := T.bare_regular hG hk A.alpha_nonneg A.radius_pos hd (rep_fin v) (rep_off v)
  have hu (r : ℝ) (p : Option ℝ) :
      globalCost P.L 1 q r p T.marked ≤ globalCost P.L 1 q r p (A.mainFormula g m n v) +
        globalCost P.L 1 q r p (T.marked - T.bare) := by
    have h := globalCost_sum (F := T.bare) (G := T.marked - T.bare) q r p
      (fun X hx => (ht X hx).fixed.smooth 0)
      (fun X hx => ((T.regular_marked X).sub (ht X hx)).fixed.smooth 0)
    rw [add_sub_cancel] at h
    refine h.trans (add_le_add (polymerNorm_mono_poly fun X hx => ?_) le_rfl)
    rw [T.bare_eq_principal (rep_poly v) (rep_off v) hx]; exact le_rfl
  obtain ⟨hf₀,hs₀⟩ := H.main_bound he hG ha le_rfl hl n y v q hq
  have hw := (rep_norm v).trans_ne ENNReal.ofReal_ne_top
  have ht' := (rep_jet v).trans_ne ENNReal.ofReal_ne_top
  have hf₁ := hf A g m H n y _ _ T hK (rep_poly v) (rep_off v) hw q hq
  have hs₁ := hs A g m H n y _ _ T hK (rep_poly v) (rep_off v) hw ht' q hq
  have ha₀ : ENNReal.ofReal (Anchored.size v) = a := Anchored.size_eq v
  have hs₂ : ENNReal.ofReal (Anchored.starNorm v) = s := Anchored.star_eq v
  have hw₁ : globalFieldNorm P.L 0 0 A.S.rg.h (2*P.κ) (fun X => rep v X) = a :=
    (rep_norm v).trans ha₀
  have hw₂ : starSize A 0 (rep v) = s := (rep_jet v).trans hs₂
  have hcost : 0 ≤ P.starCost * ε^(9/4:ℝ) := by
    have := N.hi_pos
    have := P.cp
    unfold Plan.starCost; positivity
  rw [hw₁] at hf₁
  rw [hw₁,hw₂] at hs₁
  rw [ha₀] at hf₀
  rw [ENNReal.ofReal_add (apply_nonneg Anchored.starNorm v)
    (mul_nonneg hcost (apply_nonneg Anchored.size v)),ENNReal.ofReal_mul hcost,hs₂,ha₀] at hs₀
  exact ⟨combine_bound (by positivity) hC.le
    (mul_le_of_le_one_right hC.le (Real.rpow_le_one hε.le hε' (by norm_num)))
    (hu A.S.rg.h (some P.κ)) hf₀ hf₁,
    combine_bound (by positivity) hE.le (mul_le_of_le_one_right hE.le hε')
      (hu A.S.rg.t none) hs₀ hs₁⟩

def shiftPrice (P : Plan N) (K₂ C E : ℝ) :=
  max (fieldPrice C) (starPrice K₂ E * (1+P.starCost))

lemma mix_bound {a b x z : ℝ≥0∞} {r s t : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hf : a ≤ ENNReal.ofReal r * x)
    (hz : b ≤ ENNReal.ofReal s * (z + ENNReal.ofReal (t * ε^(9/4:ℝ)) * x)) :
    a ≤ ENNReal.ofReal (max r (s * (1+t))) * x ∧
      max b (ENNReal.ofReal (ε^2)*a) ≤
        ENNReal.ofReal (max r (s * (1+t))) * max z (ENNReal.ofReal (ε^2)*x) := by
  let W := ENNReal.ofReal (max r (s * (1+t)))
  have ha : a ≤ W*x := hf.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
  have hpow : ε^(9/4:ℝ) ≤ ε^2 := by
    rw [← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_ge he he' (by norm_num)
  refine ⟨ha,max_le ?_ ?_⟩
  · refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le))
    rw [ENNReal.ofReal_mul hs,mul_assoc,ENNReal.ofReal_add zero_le_one ht,
      ENNReal.ofReal_one,add_mul,one_mul,ENNReal.ofReal_mul ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hpow) zero_le).trans (le_max_right _ _)) zero_le)) zero_le
  · refine (mul_le_mul_of_nonneg_left ha zero_le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le

theorem ShiftReady.estimate (R : ShiftReady D P K₂ C E ε) :
    ShiftEstimate D P ε (shiftPrice P K₂ C E) := by
  intro A g m H n B k hk
  obtain ⟨y,hy⟩ := hk.1.1.1
  obtain ⟨_,_,hG⟩ := R.2.2.2.2.2.2.2 A
  obtain ⟨_,T,hK,he⟩ := hk.with_line hy H R.2.2.2.2.1 hG (by linarith [P.κp]) n
  rw [he]
  have h := R.full H n (hk.vector hy) T hK (q := 0) (by norm_num)
  have ht : 0 ≤ P.starCost := by
    have := P.cp
    have := N.hi_pos
    unfold Plan.starCost; positivity
  have hs : 0 ≤ starPrice K₂ E := by
    have := R.2.1
    have := R.2.2.2.1
    unfold starPrice; positivity
  exact mix_bound A.S.small.range.1 (A.S.small.range.2.trans (by norm_num)) ht hs h.1 h.2

/-- This is the field MarkInput.shift with the plan chosen by ward_plans_uniform. -/
theorem shift_estimate (D : DCutoff) (hl : (4096:ℝ)^9 ≤ P.L) (hp : P.atWeight 10)
    (h₂ : 0 < K₂) (hq : P.doubleAt (10+4) K₂) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, ShiftEstimate D P ε C := by
  obtain ⟨C,hC,E,_,hr⟩ := shift_ready D hl hp h₂ hq
  exact ⟨shiftPrice P K₂ C E,lt_of_lt_of_le (show 0 < fieldPrice C from by
    unfold fieldPrice; positivity) (le_max_left _ _),hr.mono fun _ h => h.estimate⟩

end
end ConformalPhi4.Volume
