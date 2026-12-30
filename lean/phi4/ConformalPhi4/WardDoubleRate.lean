import ConformalPhi4.WardDoubleStar

/-! The autonomy and smallness estimates for G₂κ input on the star circle. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}

/-- A prescribed coefficient for the background budget. -/
theorem choose_gate_at (P : Plan N) {b CL cL es er : ℝ} (W : ℝ)
    (hB : 0 < B) (hb : 0 < b) (hC : 0 < CL) (hc : 0 < cL) (hs : 0 < es) (hr : 0 < er) :
    ∃ R > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ Ioc 0 (P.A*ε), ∀ v ∈ Icc ε (ε^(1/4:ℝ)),
      ∀ a ≤ ENNReal.ofReal (W * v), Gate B b CL cL es er x (R*v) a := by
  let U := max B (W/P.A)
  have hU : B ≤ U := le_max_left _ _
  obtain ⟨R,hR,hs'⟩ := choose_gate P (hB.trans_le hU) hb hC hc hs hr
  refine ⟨R,hR,?_⟩
  have ha := P.Ap
  have hp : 0 ≤ P.starCost := by
    have := P.cp
    have := N.hi_pos
    unfold Plan.starCost; positivity
  have hcl := P.Cp
  have hk := P.kp
  have hw : W ≤ max (hRate P U) (starRate P U) := by
    apply le_trans _ (le_max_right _ _)
    exact ((div_le_iff₀ ha).mp (le_max_right B (W/P.A))).trans
      (le_add_of_nonneg_left (by positivity))
  filter_upwards [hs',self_mem_nhdsWithin] with ε hε he
  intro x hx v hv a h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hε x hx v hv a
    (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw
      ((show 0 < ε from he).le.trans hv.1))))
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,(mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hU) zero_le).trans h₇⟩

def doubleRate (P : Plan N) (K₂ B : ℝ) := (1 + K₂/P.K₀) * starRate P B

theorem Dynamics.Critical.double_rate (H : A.Critical g m) (he : P.A*ε ≤ 1)
    (k : ℕ) {K : Family A} (hK : (fun X => (K X).toFun) = A.bulkInput g m k)
    (w : Family A) (hB : 0 < B) (h₂ : 0 < K₂) :
    (stepCost K w P.L ε (D.center P.L ε) (2*P.κ) P.c K₂ B 0).2 ≤
      ENNReal.ofReal (doubleRate P K₂ B * ε) := by
  let a := 1 + K₂/P.K₀
  have h₀ := P.kp
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ht : K₂ ≤ a * P.K₀ := by
    unfold a
    rw [add_mul,div_mul_cancel₀ _ h₀.ne']
    exact le_add_of_nonneg_left (by positivity)
  have h := (H.rates he k hK w hB).2
  unfold doubleRate
  rw [mul_assoc,ENNReal.ofReal_mul (zero_le_one.trans ha)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le)
  simp only [stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
  conv_rhs => rw [mul_add,← mul_assoc]
  have hk : P.κ ≤ 2 * P.κ := by linarith [P.κp]
  exact add_le_add (mul_le_mul ((ENNReal.ofReal_le_ofReal ht).trans_eq
    (ENNReal.ofReal_mul (zero_le_one.trans ha))) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Dynamics.field_mono (A := A) hk) zero_le)) zero_le zero_le)
    (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr ha))

def DoubleStarBound (D : DCutoff) (P : Plan N) (p ε C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (k : ℕ) (y : Blk) (w K : Family A)
    (T : StepLine A.J.M P.odd (A.input g m k) K w y),
    (fun X => (K X).toFun) = A.bulkInput g m k →
    SupportedOnPolymers P.L 0 (fun X => w X) → (∀ X, y ∉ X → ∀ φ, w X φ = 0) →
    let a := globalFieldNorm P.L 0 0 A.S.rg.h (2*P.κ) (fun X => w X)
    a ≠ ⊤ → starSize A 0 w ≠ ⊤ → ∀ q ≤ p,
      globalZeroNorm P.L 1 q A.S.rg.t (T.marked - T.bare) ≤
        ENNReal.ofReal (C * ε) * (starSize A 0 w + ENNReal.ofReal (P.starCost * ε^(9/4:ℝ)) * a)

theorem double_star_bound (D : DCutoff) (hp : P.atWeight p) (h₂ : 0 < K₂)
    (hq : P.doubleAt (p+4) K₂) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, D.DoubleStarBound P p ε C := by
  obtain ⟨CL,hCL,cL,hcL,es,hes,er,her,e₁,he₁,h₁⟩ := hp
  obtain ⟨B,hB,b,hb,_,_,_,_,e₂,he₂,h₂'⟩ := hq
  have hE : 0 < er := by linarith
  obtain ⟨R,hR,hgate⟩ := choose_gate_at P (doubleRate P K₂ B) hB hb hCL hcL hes hE
  let W := StepLine.restPrice P.K₀ CL es er B
  have h₀ := P.kp
  have hW : 0 < W := by unfold W StepLine.restPrice StepLine.extractPrice; positivity
  refine ⟨W*R*K₂,by positivity,?_⟩
  filter_upwards [hgate,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₂),
    eventually_power_le P.A one_pos (by norm_num : (0:ℝ)<1)] with ε hG hε₁ hε₂ he'
  have he : P.A*ε ≤ 1 := by simpa using he'
  intro A g m H k y w K T hK hw hy a hf hz q hq
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hle : ε ≤ ε^(1/4:ℝ) := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num))
  obtain ⟨L₁,S₁⟩ := h₁ ε ⟨hε,hε₁⟩ _ A.S.range A.J.D A.J.M
  obtain ⟨⟨_,L₂⟩,S₂⟩ := h₂' ε ⟨hε,hε₂⟩ _ A.S.range A.J.D A.J.M
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hi := H.input_bounds he k
  rw [← hK] at hi
  have hk : P.κ ≤ 2*P.κ := by linarith [P.κp]
  have hKf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) ((Dynamics.field_mono (A := A) hk).trans hi.1)
  have hKz := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.2
  obtain ⟨hd,hd',hv,_,hr,hu,hu'⟩ := hG _ A.S.range _ ⟨le_rfl,hle⟩ _
    (H.double_rate he k hK w hB h₂)
  have hZ := T.star_error L₁ S₁ L₂ S₂ P.κp.le (P.κp.le.trans hk) A.alpha_nonneg P.kp
    A.S.pos A.radius_pos (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm k)
    (H.couplings he k) hCL hes hE hB hb hs hw hy hd hd' hv hKf hKz hf hz hu hu' hr
  refine (polymerNorm_weight_mono (L := P.L) (i := 1) hq
    (fun X => zeroFieldNorm A.S.rg.t ((T.marked-T.bare) X))).trans (hZ.trans ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (show 0 ≤ W*(R*ε) by positivity),
    show W*(R*ε)*K₂ = W*R*K₂*ε by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal A.S.ratio) zero_le)) zero_le

end
end ConformalPhi4.Flow.FC.DCutoff
