import ConformalPhi4.UV.Prefix.Expansion

/-! 周期估计的门限只依赖方案。允许归一化核随 ε 变化。 -/
open MeasureTheory Finset Filter Topology
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Classical

attribute [local irreducible] Dg fibreLoss
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
set_option maxHeartbeats 1600000

theorem Boosted.strong_uniform {r : ℝ} (h : Boosted P r) :
    ∀ᶠ e in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ D : DCutoff, ∀ A : D.Dynamics P e, Strong A (r*P.κ) (r*P.κ') := by
  obtain ⟨K,B,H,e,he,h⟩ := h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with ε hε he' D A
  exact ⟨B,K,H,h ε ⟨hε,le_of_lt he'⟩ _ A.S.range A.J.D A.J.M⟩

theorem room_uniform (h : Boosted P 27) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ D : DCutoff, ∀ A : D.Dynamics P e, Room A := by
  have hb : Tendsto latticeBase (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/14:ℝ) < 0)
  have hr := tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1/4:ℝ) < 0)
  have ht := (budget_small P).and ((hb.eventually (eventually_ge_atTop
    (reserve P.L * loadFactor (fibreLoss P.L)^9))).and
    ((hb.eventually (eventually_ge_atTop (2*(P.L:ℝ)^5))).and
    (hr.eventually (eventually_ge_atTop ((P.L:ℝ)/P.c)))))
  obtain ⟨d,hd,hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  have hd' : 0 < min d (min 1 P.cL) / P.A :=
    div_pos (lt_min hd (lt_min one_pos P.clp)) P.Ap
  filter_upwards [h.strong_uniform,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd')] with e he ht' D A
  have hl : P.A * e < min d (min 1 P.cL) := by
    rw [mul_comm]; exact (lt_div_iff₀ P.Ap).mp ht'
  obtain ⟨hd₁,hl⟩ := lt_min_iff.mp hl
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hl
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hlt (show D.center P.L e ∈ Set.Ioo 0 d from
    ⟨A.S.pos,A.S.range.2.trans_lt hd₁⟩)
  refine ⟨he D A,h₁.le,?_,h₄,h₃,h₅,?_⟩
  · rw [diskRadius,← div_eq_mul_inv,lt_div_iff₀ A.S.pos,one_mul]
    exact A.S.range.2.trans_lt h₂
  · change (P.L:ℝ)^((3+e)/4) ≤ P.c * (D.center P.L e)^(-(1/4):ℝ)
    refine le_trans (b := (P.L:ℝ)^ (1:ℝ)) (Real.rpow_le_rpow_of_exponent_le P.L1.le
      (by linarith [A.S.small.range.2])) ?_
    rw [Real.rpow_one,mul_comm]
    exact (div_le_iff₀ P.cp).mp h₆

theorem markRoom_uniform (h : Boosted P 27) (h' : Boosted P 81) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ D : DCutoff, ∀ A : D.Dynamics P e, MarkRoom A := by
  have ht := (base_power 0 (1/2) (by norm_num) (bulkConstant P)).eventually
    (ge_mem_nhds (div_pos (threshold_pos P) (by norm_num : (0:ℝ)<3)))
  obtain ⟨d,hd,ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (markBudget_eventually P)
  filter_upwards [room_uniform h,h'.strong_uniform,ht,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hd P.Ap))] with e he hs hu hl D A
  refine ⟨he D A,hs D A,by simpa using hu,ht' (show D.center P.L e ∈ Set.Ioo 0 d from ?_)⟩
  exact ⟨A.S.pos,A.S.range.2.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ P.Ap).mp hl)⟩


theorem terminal_uniform (hp : Boosted P 27) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ D : DCutoff, ∀ A : D.Dynamics P e, TerminalRoom A := by
  have h : Continuous (endCost P) := by unfold endCost; fun_prop
  have h' : Continuous fun e => P.coeff*e + 6*endCost P e := by fun_prop
  have h₁ : endCost P 0 < 1/4 := by norm_num [endCost]
  have h₂ : P.coeff*0 + 6*endCost P 0 < Real.log 2 / 2 := by
    simpa [endCost] using half_pos (Real.log_pos (one_lt_two : (1:ℝ) < 2))
  filter_upwards [room_uniform hp,
    mem_nhdsWithin_of_mem_nhds (h.continuousAt.preimage_mem_nhds (ge_mem_nhds h₁)),
    mem_nhdsWithin_of_mem_nhds (h'.continuousAt.preimage_mem_nhds (ge_mem_nhds h₂))] with e he hu hv D A
  exact ⟨he D A,hu,hv⟩

end
end ConformalPhi4.Volume
