import ConformalPhi4.WardCorner
import ConformalPhi4.Volume.Background

/-! The background itself has spare weight at every scale. Apply
the two step estimates at the constant corner before subtracting Q. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ConformalPhi4.Flow.FC.DCutoff
noncomputable section
open BMS Tiling Dynamics Volume
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N} {ε p : ℝ}

def BulkSpare (D : DCutoff) (P : Plan N) (p ε : ℝ) : Prop :=
  ∀ (A : D.Dynamics P ε) (g m : ℝ), A.Critical g m → ∀ n,
    globalFieldNorm P.L 0 p A.S.rg.h P.κ (A.bulkInput g m n) ≤ ENNReal.ofReal 1

theorem bulk_spare (D : DCutoff) (hp : P.atWeight p) (hq : P.atWeight (p+4)) :
    ∀ᶠ ε in 𝓝[>] 0, D.BulkSpare P p ε := by
  obtain ⟨CL,hCL,cL,hcL,es,hes,er,_,e₁,he₁,h₁⟩ := hp
  obtain ⟨B,hB,b,hb,t₀,_,R,_,e₂,he₂,h₂⟩ := hq
  have hK₀ := P.kp
  let d := min b (min (es/B) ((1/2)/(P.K₀*B)))
  have hd : 0 < d := by unfold d; positivity
  have hd₀ : d ≤ b := min_le_left _ _
  have hd₁ : B*d ≤ es := by
    rw [mul_comm]; exact (le_div_iff₀ hB).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hd₂ : P.K₀*(B*d) ≤ 1/2 := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (mul_pos hK₀ hB)).mp ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [costs_small P B hd,eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₁),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds he₂),
    eventually_power_le (P.K₀ * (CL/cL) * P.A) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ)<1)] with ε he hε₁ hε₂ hε'
  intro A g m H n
  cases n with
  | zero =>
    rw [bare_input]
    change globalFieldNorm P.L 0 p A.S.rg.h P.κ (hσ := A.S.rg.hσ) (fun _ _ => 0) ≤ _
    simp [globalFieldNorm,polymerNorm,fieldNorm]
  | succ k =>
    let w : A.V FSp.Δ₀ := 0
    obtain ⟨K,hK,⟨T⟩⟩ := H.step_line he.1 k (A.representative w) (rep_support w)
      (by rw [rep_eq]; exact (Anchored.spec w).field) (rep_anchor w)
    have hε := A.S.small.range.1
    obtain ⟨L₁,S₁⟩ := h₁ ε ⟨hε,hε₁⟩ _ A.S.range A.J.D A.J.M
    obtain ⟨L₂,S₂⟩ := h₂ ε ⟨hε,hε₂⟩ _ A.S.range A.J.D A.J.M
    have hs : SupportedOnPolymers P.L 0 (fun X => K X) := by
      rw [hK]; exact stepInputK_supported _ (H.adm k).support
    have hi := H.input_bounds he.1 k
    rw [← hK] at hi
    have hn := (H.cost_le he.1 k he.2.1 he.2.2 hK (A.representative w)).1
    have hm := (mul_le_mul_of_nonneg_left hn (zero_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal B))
    have hm' := hm.trans (by rw [← ENNReal.ofReal_mul hB.le]; exact ENNReal.ofReal_le_ofReal hd₁ :
      ENNReal.ofReal B * ENNReal.ofReal d ≤ ENNReal.ofReal es)
    have hf := T.bounds L₁ S₁ L₂ S₂ P.κp.le A.alpha_nonneg
      (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num) (H.adm k) (H.couplings he.1 k)
      hs (rep_support w) 0
      (by simp only [lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
            ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.1)
      (by simp only [lineSize,norm_zero,ENNReal.ofReal_zero,zero_mul,add_zero]
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
            ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hi.2)
    have hj := (hf.1 (hn.trans (ENNReal.ofReal_le_ofReal hd₀)) hm').trans
      (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) zero_le)
    rw [background_update H k 0 (values (A.representative w)) 0,
      corner_output H T hK (rep_support w),relabelRemainder_globalFieldNorm (R := T.output 0) P.odd.pos _ _ _
        (fun X _ => (T.regular 0 X).fixed.smooth 0)]
    refine hj.trans ?_
    have hx : 0 < D.center P.L ε := A.S.pos
    rw [← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hK₀.le]
    apply ENNReal.ofReal_le_ofReal
    simp only [Real.rpow_one,Real.rpow_zero,mul_one] at hε'
    rw [div_mul_eq_div_div,div_inv_eq_mul,mul_add]
    have h := mul_le_mul_of_nonneg_left A.S.range.2 (show 0 ≤ P.K₀*(CL/cL) by positivity)
    linarith only [hd₂,hε',h]

end
end ConformalPhi4.Flow.FC.DCutoff
