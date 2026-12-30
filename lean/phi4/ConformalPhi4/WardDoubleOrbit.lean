import ConformalPhi4.WardDoubleField

/-! Lemma 3.1 for an input controlled by G₂κ. The price and the background
radius are chosen at fixed L, before ε, the bare coupling, and depth. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling
set_option maxHeartbeats 1200000

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {ε p K₂ C B : ℝ} {A : D.Dynamics P ε} {g m : ℝ}
attribute [local irreducible] Dg

theorem Dynamics.double_scale (A : D.Dynamics P ε) :
    3*(2*P.κ) * (P.L:ℝ)^(1-2*scalingDimension ε) ≤ P.κ := by
  have hd : (P.L:ℝ)^(1-2*scalingDimension ε) ≤ (P.L:ℝ)^(-(2/5):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le P.L1.le (by unfold scalingDimension; linarith [A.S.small.range.2])
  have hr : 3*(P.L:ℝ)^(1-2*scalingDimension ε) ≤ 1/2 := by linarith [P.reg]
  linarith only [mul_le_mul_of_nonneg_left hr P.κp.le]

def DoubleFieldBound (D : DCutoff) (P : Plan N) (ε C : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ (k : ℕ) (y : Blk) (w K : Family A)
    (T : StepLine A.J.M P.odd (A.input g m k) K w y),
    (fun X => (K X).toFun) = A.bulkInput g m k →
    SupportedOnPolymers P.L 0 (fun X => w X) → (∀ X, y ∉ X → ∀ φ, w X φ = 0) →
    let a := globalFieldNorm P.L 0 0 A.S.rg.h (2*P.κ) (fun X => w X)
    a ≠ ⊤ → ∀ q ≤ 10,
      globalFieldNorm P.L 1 q A.S.rg.h P.κ (T.marked - T.bare) ≤ ENNReal.ofReal (C * ε^(1/4:ℝ)) * a

theorem double_field_bound (D : DCutoff) (hl : (4096:ℝ)^9 ≤ P.L)
    (hp : P.atWeight 10) (hq : P.doubleAt (10+4) K₂) :
    ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, D.DoubleFieldBound P ε C := by
  obtain ⟨CL,hCL,cL,hcL,es,hes,er,her,e₁,he₁,h₁⟩ := hp
  obtain ⟨B₂,hB₂,_,_,_,_,_,_,e₂,he₂,h₂⟩ := hq
  have hE : 0 < er := by linarith
  let B := max B₂ (Joint.price P.L)
  let b := ((Dg P.L:ℝ) * Joint.price P.L)⁻¹
  have hD := zero_lt_one.trans_le (one_le_Dg (L := P.L))
  have hp' := Joint.price_pos P.odd
  have hB : 0 < B := hB₂.trans_le (le_max_left _ _)
  have hb : 0 < b := inv_pos.mpr (mul_pos hD hp')
  have hroot : (Dg P.L:ℝ) * (Joint.price P.L * b) ≤ 1 := by
    rw [← mul_assoc]; exact (mul_inv_cancel₀ (mul_pos hD hp').ne').le
  obtain ⟨R,hR,hgate⟩ := choose_gate_at P (hRate P B) hB hb hCL hcL hes hE
  let W := StepLine.restPrice P.K₀ CL es er B
  have h₀ := P.kp
  have hW : 0 < W := by unfold W StepLine.restPrice StepLine.extractPrice; positivity
  refine ⟨W*R,by positivity,?_⟩
  filter_upwards [hgate,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₂),
    eventually_power_le P.A one_pos (by norm_num : (0:ℝ)<1)] with ε hG hε₁ hε₂ he'
  have he : P.A*ε ≤ 1 := by simpa using he'
  intro A g m H k y w K T hK hw hy a hf q hq
  have hε := A.S.small.range.1
  have hε' := A.S.small.range.2.trans (by norm_num : (1/5:ℝ) ≤ 1)
  have hle : ε ≤ ε^(1/4:ℝ) := (Real.rpow_one ε).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hε hε' (by norm_num))
  obtain ⟨L₁,S₁⟩ := h₁ ε ⟨hε,hε₁⟩ _ A.S.range A.J.D A.J.M
  obtain ⟨⟨_,L₂⟩,_⟩ := h₂ ε ⟨hε,hε₂⟩ _ A.S.range A.J.D A.J.M
  have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
    rw [hK]; exact stepInputK_supported _ (H.adm k).support
  have hi := H.input_bounds he k
  rw [← hK] at hi
  have hk : P.κ ≤ 2*P.κ := by linarith [P.κp]
  have hm := Dynamics.field_mono (A := A) (f := fun X => K X) hk
  have hKf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) (hm.trans hi.1)
  have hbudget : (stepCost K w P.L ε (D.center P.L ε) (2*P.κ) P.c K₂ B 0).1 ≤
      ENNReal.ofReal (hRate P B * ε^(1/4:ℝ)) := by
    refine le_trans ?_ (H.rates he k hK w hB).1
    simp only [stepCost,lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
    exact add_le_add hm le_rfl
  obtain ⟨hd,hd',hv,hr,_,hu,hu'⟩ := hG _ A.S.range _ ⟨hle,le_rfl⟩ _ hbudget
  have hdim : 0 ≤ scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  have hF := T.field_error L₁ S₁ L₂ hl hdim A.double_scale P.κp.le (P.κp.le.trans hk)
    A.alpha_nonneg P.kp A.S.pos A.radius_pos (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)
    (H.adm k) (H.couplings he k) hCL hes hE hB hb (le_max_left _ _) (le_max_right _ _)
    hroot hs hw hy hd hd' hv hKf hf hu hu' hr
  refine (polymerNorm_weight_mono (L := P.L) (i := 1) hq
    (fun X => fieldNorm A.S.rg.h P.κ ((T.marked-T.bare) X))).trans ?_
  rw [mul_assoc W R]
  exact hF

end
end ConformalPhi4.Flow.FC.DCutoff
