import ConformalPhi4.Limit.Result
import ConformalPhi4.Volume.SharedPlans

/-! 合并使用的量词次序。先固定体估计的常数和 G，再让 B 选标记投影常数 J，
最后选 L。对接只消耗在这个 P 上的 MarkInput。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume

variable {D : DCutoff}

theorem shared_limit_of_BMS (H : BMS.BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : BMS.NoiseBasis ρ), D.Uniform N ∧
      ∃ K > (0:ℝ), ∃ K₂ > (0:ℝ), ∃ K₃ > (0:ℝ), ∃ κ κ' c A G Gh : ℝ,
      ∀ J : ℝ, 0 ≤ J → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
        ∃ P : BMS.Plan N, P.L = L ∧ P.κ = κ ∧ P.κ' = κ' ∧ P.c = c ∧ P.A = A ∧
          P.G = G ∧ P.Gh = Gh ∧ (4096:ℝ)^9 ≤ P.L ∧ P.K₀ = K ∧
          P.atWeight 10 ∧ P.atWeight (10+4) ∧ doubleEstimate P (10+4) K₂ ∧
          sourceEstimateAt P ∧ P.atWeight (10+1) ∧ P.atWeight (10+5) ∧
          Boosted P 27 ∧ Boosted P 81 ∧ Input D P ∧
          (∃ CL₃ G₃ : ℝ, ∃ e₃ > 0, ∀ ε ∈ Set.Ioc 0 e₃, ∀ g ∈ Set.Ioc 0 (P.A*ε),
            ∀ (d : BMS.CovarianceData N.K₁ 6 P.L ε) (M : BMS.FluctuationLaw d),
              BMS.LocalEstimates N.K₁ K₃ P.Kv CL₃ P.A (P.κ/2) (P.κ'/2) P.c (1/8) G₃
                6 P.L (by decide) ε g 0 d M) ∧
          (MarkInput D P J → ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioc 0 ε₀,
            Nonempty (D.Dynamics P ε) ∧ ∀ a : D.Dynamics P ε, JointConclusion a) := by
  obtain ⟨ρ,N,hu⟩ := DCutoff.uniform hD
  obtain ⟨K,hK,K₂,hK₂,K₃,hK₃,κ,κ',c,A,G,Gh,hp⟩ := shared_plans 10 H N
  refine ⟨ρ,N,hu,K,hK,K₂,hK₂,K₃,hK₃,κ,κ',c,A,G,Gh,fun J hJ => ?_⟩
  have hlarge : ∀ᶠ L : ℕ in atTop, 513*J < (L:ℝ)^Abstract.η :=
    ((tendsto_rpow_atTop (by norm_num [Abstract.η] : 0 < Abstract.η)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  have hwide : ∀ᶠ L : ℕ in atTop, (4096:ℝ)^9 ≤ L :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hp.and (hlarge.and hwide))
  refine ⟨max l 3,le_max_right _ _,fun L hL ho => ?_⟩
  obtain ⟨h,ht,hw⟩ := hl L ((le_max_left _ _).trans hL)
  obtain ⟨P,hPL,hκ,hκ',hc,hA,hG,hGh,hsrc,h₁₁,h₁₅,h₀,h₂,h₁₀,h₁₄,b₁,b₂,hd,h₃⟩ := h ho
  rw [← hPL] at ht hw
  refine ⟨P,hPL,hκ,hκ',hc,hA,hG,hGh,hw,h₀,h₁₀,h₁₄,h₂,hsrc,h₁₁,h₁₅,b₁,b₂,hd D,h₃,fun hm => ?_⟩
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hu.dynamics P).and ((hd D).result hm hJ ht h₁₀ h₁₄ b₁ b₂))

end
end ConformalPhi4.Limit
