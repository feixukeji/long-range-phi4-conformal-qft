import ConformalPhi4.Volume.CutLaw
import ConformalPhi4.Volume.Propagate

/-! Choice of finite-cutoff data before the test and all three cutoffs.
The unconditional result only uses BMS. The estimates provided by B on a
common plan can be specialized to one ε interval without changing this order. -/
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS

variable {D : DCutoff} {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {K : ℝ}

/-- Specialize to one fixed enhanced weight. K is the projection constant
chosen before the block size in the marking theorem. -/
theorem MarkInput.simultaneous (h : MarkInput D P K) (p : ℝ) (hp : p ≤ 10) :
    ∃ U V : ℝ → ℝ, ∃ H > 0, ∃ J > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ShiftEstimate D P ε H ∧ ProjectionEstimate D P ε K J ∧
      ∀ R : ℝ, 0 ≤ R → (0 < U R ∧ SourceEstimate D P ε R (U R)) ∧
        (0 < V R ∧ MergeEstimate D P ε p R (V R)) := by
  obtain ⟨U,hu⟩ := h.source
  obtain ⟨V,hv⟩ := h.merge p hp
  obtain ⟨H,hH,hs⟩ := h.shift
  obtain ⟨J,hJ,hp⟩ := h.projection
  refine ⟨U,V,H,hH,J,hJ,?_⟩
  filter_upwards [hs,hp,hu,hv] with ε he ht hu hv
  exact ⟨he,ht,fun R hr => ⟨hu R hr,hv R hr⟩⟩

/-- The actual finite cutoff part, including existence and finiteness of both
integrals used in the iterated quotient. No uniform moment assertion here. -/
def FiniteLaws (D : DCutoff) (L : ℕ) (Δ g m : ℝ) : Prop :=
  ∀ q, ∃ η : ℕ → Measure Sm, (∀ i, ShellLaw D Δ (period L i q) L (η i)) ∧
    ∀ n k, ∃! ν : Measure (Field R3), D.IsCut Δ g m L n k q ν ∧
      ∀ f : 𝓢(R3,ℝ), HasCompactSupport f →
        let a := side L (n+k) q
        let j := bareSource ((L:ℝ)^n) Δ f
        let denominator := descend L Δ η (n+k) (fun ζ => Real.exp (-D.V Δ g m a ζ))
        Integrable (fun φ => Real.exp (φ f)) ν ∧ 0 < denominator ∧
          (∫ φ, Real.exp (φ f) ∂ν) = descend L Δ η (n+k) (gibbs D Δ g m a j) / denominator

theorem finite_laws {L : ℕ} {Δ g : ℝ} (D : DCutoff) (hL : 1 ≤ L)
    (hd : 1 ≤ 2*Δ) (hg : 0 < g) (m : ℝ) : FiniteLaws D L Δ g m := by
  intro q
  obtain ⟨η,hη⟩ := exists_shells D hL Δ q
  refine ⟨η,hη,fun n k => ?_⟩
  obtain ⟨ν,hν,huniq⟩ := D.existsUnique_cut Δ hL hg m n k q
  refine ⟨ν,⟨hν,?_⟩,fun μ hμ => huniq μ hμ.1⟩
  intro f hf a j denom
  obtain ⟨γ,hγ⟩ := D.exists_gaussian Δ hL (n+k) q
  have := hγ.1
  refine ⟨(cut_laplace hL hg hν hγ hf).1,?_,cut_descend hL hd hg hν hf hη⟩
  have he : (∫ ζ, Real.exp (-D.V Δ g m a ζ) ∂γ) = denom := partition hL hd hη hγ hg m
  rw [← he]
  exact integral_exp_pos (D.integrable_density hg Δ m a)

theorem finiteFamily_of_BMS (H : BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ) (L₀ : ℕ), 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ P : Plan N, P.L = L ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧
        ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc 0 ε₀,
          P.A*ε ≤ 1 ∧ D.MarkedBound P 10 ε C ∧ D.RestBound P 10 ε B ∧
          ∃ (A : D.Dynamics P ε) (g₁ g₂ : ℝ) (μc : ℝ → ℝ),
            0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Ioo g₁ g₂, A.Critical g (μc g) ∧
              FiniteLaws D L (scalingDimension ε) g (μc g) := by
  obtain ⟨ρ,N,L₀,h₀,h⟩ := remainderFamily_of_BMS H hD
  refine ⟨ρ,N,L₀,h₀,fun L hL ho => ?_⟩
  obtain ⟨P,hP,hp,hq,C,hC,B,hB,e,he,hh⟩ := h L hL ho
  refine ⟨P,hP,hp,hq,C,hC,B,hB,e,he,fun ε hε => ?_⟩
  obtain ⟨ha,hb,hr,A,g₁,g₂,μc,h₁,h₂,hc⟩ := hh ε hε
  have hd : 1 ≤ 2*scalingDimension ε := by unfold scalingDimension; linarith [A.S.small.range.2]
  exact ⟨ha,hb,hr,A,g₁,g₂,μc,h₁,h₂,fun g hg =>
    ⟨(hc g hg).1,finite_laws D ho.pos hd (h₁.trans hg.1) _⟩⟩

end
end ConformalPhi4.Volume
