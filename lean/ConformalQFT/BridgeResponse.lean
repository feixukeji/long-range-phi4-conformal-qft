import ConformalQFT.BridgeResponseBound

/-! Uniform one-mark estimate for the periodic continuum step. Both
allowances are fixed using the block size alone. The smallness window
then works for every admissible choice of the cutoff and the shell. -/
namespace ConformalQFT.Lattice.Bridge
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical
open Mesh.Quotient.Marks (allowance shrink_window)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
set_option Elab.async false
attribute [local irreducible] Dg RG.Shell.step Volume.fibreLoss Volume.fluctBudget Volume.smallCost

lemma Response.discounts (L : ℕ) (θ : ℝ) :
    ∃ δ ∈ Set.Ioc (0:ℝ) 1, δ/θ ≤ 1/16 ∧ (L:ℝ)^5 * (10*δ) ≤ 1/32 := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ/θ ≤ 1/16 :=
    (continuous_id.div_const θ).continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, (L:ℝ)^5 * (10*δ) ≤ 1/32 :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by norm_num))
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (h₁.and h₂)).exists

theorem response_uniform {ρ : Mollifier R3} {N : NoiseBasis ρ} (P : Plan N) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T > (0:ℝ), ∀ {D : DCutoff} (A : D.Dynamics P ε),
    Wide P → Volume.Room A → ∀ (J : A.S.rg.Shell) (y : A.S.rg.Point),
    A.S.rg.size y ≤ 1/4 → ∀ {a : ℕ} [NeZero a] [NeZero P.L], 29 ≤ a →
    ∀ {γ : Measure Sm}, GoodLaw A J a γ → ∀ K : Volume.Activities (a*P.L),
    Uniform A K → Aligned A y J.D.cov.C K → Response A J y γ K T := by
  obtain ⟨θ,hθ,hsum⟩ := allowance P.L
  obtain ⟨δ,hδ,hd,hb⟩ := Response.discounts P.L θ
  obtain ⟨x,hx,hsmall⟩ := shrink_window hθ.1 hδ.1 P.clp (Volume.bulkConstant P) P.CL P.CL
  filter_upwards [Ioc_mem_nhdsGT hx,Ioc_mem_nhdsGT (div_pos hx P.Ap)] with ε hε hε'
  refine ⟨θ⁻¹,inv_pos.mpr hθ.1,?_⟩
  intro D A _ room J y hy a _ _ ha γ law K hk hal
  have hs : A.S.rg.size y ≤ 1 := hy.trans (by norm_num)
  have h := A.S.rg.input_adm A.budget.box hs
  have he : P.A*ε ≤ x := by rw [mul_comm]; exact (le_div_iff₀ P.Ap).mp hε'.2
  have hd' : D.center P.L ε ∈ Set.Ioc 0 x := ⟨A.S.pos,A.S.range.2.trans he⟩
  obtain ⟨_,hv,hz,_,hq⟩ := hsmall _ hd'
  have hz' : P.CL * (D.center P.L ε)^2 ≤ δ/2 := by
    have hu := pow_le_of_le_one A.S.pos.le (A.S.range.2.trans room.small) (by decide : 2 ≠ 0)
    linarith only [hz,mul_le_mul_of_nonneg_left hu P.Cp.le,mul_pos P.Cp A.S.pos]
  have hu := (roots A J y (ha.trans (Nat.le_mul_of_pos_right _ P.odd.pos)) hs room hk hal).1
  have hroot : Volume.RootBound ((P.L:ℝ)^5) (Volume.jetCost A.S.rg.h P.κ K) (δ*θ) :=
    ⟨hu.nonneg,fun i => (hu.bound i).trans (hsmall _ hε).2.2.2.1⟩
  exact Response.fixed A J y ha room h law hθ hδ hsum hq hv hz' hk hroot hd hb

end
end ConformalQFT.Lattice.Bridge
