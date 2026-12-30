import ConformalPhi4.WardBlockCompare

/-! Ward identities and continuous scale invariance for the joint limit
in Theorem D. The common input is selected before the bare interval. -/

namespace ConformalPhi4.Limit
open Flow Flow.FC Flow.FC.DCutoff Volume BMS
open MeasureTheory

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ}
  {P : Plan N} {ε g μ C B : ℝ} {A : D.Dynamics P ε} {F : Dynamics.Frame A g μ C B}
  {U : PairPlan P} {ν : Law}

/-- The integrated bare defect is exactly the response of the differentiated
bulk trajectory, for each pair of cutoffs, including either zero depth. -/
theorem WardCase.blockIdentity (d : WardCase F U ν) : BlockIdentity F d.data.gaussian := by
  let : NeZero P.L := ⟨P.odd.pos.ne'⟩
  exact d.block_of_fixed d.fixed_site

/-- The comparison is independent of the Gaussian witnesses chosen for each torus. -/
theorem WardCase.blockIdentity_of_gaussian (d : WardCase F U ν)
    {Γ : ℕ → ℕ → ℕ → Measure Sm}
    (hΓ : ∀ n l q, D.Gaussian (scalingDimension ε) P.L (n+l) q (Γ n l q)) :
    BlockIdentity F Γ := by
  have h : Γ = d.data.gaussian :=
    funext fun n => funext fun l => funext fun q => (hΓ n l q).unique (d.data.law n l q)
  exact h.symm ▸ d.blockIdentity

end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC
open BMS

/-- The full Ward family, with the zero kernel included. -/
theorem theoremDWardFamily_of_BMS : BMSEstimates → TheoremDWardFamily :=
  fun H => theoremDWardFamily_of_block H (fun d => d.blockIdentity)

end ConformalPhi4.Flow.FC
