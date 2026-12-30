import ConformalPhi4.Limit.JointTight
import ConformalPhi4.Limit.Response

/-! 同一临界区间上所有初值的共同两级弱极限。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Abstract (HasExp lap)

variable {D : DCutoff} {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N}
  {ε g μ K : ℝ} {A : D.Dynamics P ε} {Z : Test → ℝ}

theorem FamilyLimit.isLimit (hz : FamilyLimit A Z)
    (hb : ∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B)
    (hs : SingleFormula D P ε) (hc : A.Critical g μ) (hg : 0 < g) :
    ∃ v : Law, D.IsLimit (BMS.scalingDimension ε) g μ P.L v ∧
      IsProbabilityMeasure v ∧ HasExp v ∧ ∀ f : Test, HasCompactSupport f → lap v f = Z f := by
  choose u hu using fun (n m q : ℕ) => D.exists_cut (BMS.scalingDimension ε) P.odd.pos hg μ n m q
  exact joint_weak hs hc hg hu
    (fun n m => cut_tight P.odd.pos (dim_lower A) hg (hu n m))
    (fun _ => joint_tight hs hb hc hg hu) (fun _ hf => hz.tendsto hc hg hu hf)

theorem FamilyLimit.common (hz : FamilyLimit A Z)
    (hb : ∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B)
    (hs : SingleFormula D P ε) :
    ∃ ν : Law, IsProbabilityMeasure ν ∧ HasExp ν ∧
      (∀ f : Test, HasCompactSupport f → lap ν f = Z f) ∧
      ∀ g μ : ℝ, A.Critical g μ → 0 < g → D.IsLimit (BMS.scalingDimension ε) g μ P.L ν := by
  obtain ⟨⟨⟨g,μ⟩,hc,hg⟩⟩ := uv_nonempty A
  obtain ⟨v,_,hp,he,hv⟩ := hz.isLimit hb hs hc hg
  refine ⟨v,hp,he,hv,fun a b ha hb' => ?_⟩
  obtain ⟨w,hw,hp',_,hw'⟩ := hz.isLimit hb hs ha hb'
  have e : v = w := laplace_unique he fun f hf => (hv f hf).trans (hw' f hf).symm
  rwa [e]

theorem Input.isLimit (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
      0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧ HasExp ν ∧
      (∀ g ∈ Set.Ioo g₁ g₂, A.Critical g (μc g) ∧
        D.IsLimit (BMS.scalingDimension ε) g (μc g) P.L ν) ∧
      (∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B) ∧ FamilyLimit A (lap ν) := by
  filter_upwards [h.proposition41 hm hK hl hw hw',h.single] with ε hz hs
  intro A
  obtain ⟨Z,hb,hz,_⟩ := hz A
  obtain ⟨ν,hp,he,hv,hc⟩ := hz.common hb hs
  obtain ⟨g₁,g₂,μc,h₁,h₂,ht⟩ := A.interval
  refine ⟨g₁,g₂,μc,ν,h₁,h₂,hp,he,fun g hg => ⟨ht g hg,hc _ _ (ht g hg) (h₁.trans hg.1)⟩,
    hb,fun f hf => ?_⟩
  rw [hv _ hf]
  exact hz f hf

end
end ConformalPhi4.Limit
