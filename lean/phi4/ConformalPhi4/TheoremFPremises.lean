import ConformalPhi4.ThFH
import ConformalPhi4.Main

/-! 定理 F 的具体前提与红外极限之间的接口。 -/

open MeasureTheory Filter Set

namespace ConformalPhi4.Flow.FC

/-- 定理 F 入口所需的全部数据。 -/
def HasTheoremFData (Δ : ℝ) (ρ : Mollifier R3) {a : ℝ} (ha : 0 < a) (g m : ℝ) : Prop :=
  ∃ (s : SD) (v : VB s) (η : ℝ) (mw : ℕ) (ℓ : ℝ),
    s.D.Δ = Δ ∧ HΔ s ∧ SM v ∧ SMw v η mw ∧ 2 ≤ s.N ∧
    Nonempty (InsD v) ∧ RhoOf s.D ρ ℓ ∧ 0 < ℓ ∧ s.D.Nrm ∧ Bare v ρ ℓ ha g m

/-- 具体前提给出所有红外截断测度的存在，以及共同的弱极限。 -/
theorem weak_limit_of_theoremFData {Δ : ℝ} {ρ : Mollifier R3} {a : ℝ} {ha : 0 < a}
    {g m : ℝ} (h : HasTheoremFData Δ ρ ha g m) :
    ∃ ν₁ : Measure (Field R3), IsProbabilityMeasure ν₁ ∧
      ∀ (χ : IRCutoff R3) (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop atTop →
        (∃ ν : ℕ → Measure (Field R3), ∀ n, IsCutoffMeasure Δ ρ χ ha (b n) g m (ν n)) ∧
        ∀ ν : ℕ → Measure (Field R3),
          (∀ n, IsCutoffMeasure Δ ρ χ ha (b n) g m (ν n)) → WeakLim ν atTop ν₁ := by
  obtain ⟨s, v, η, mw, ℓ, rfl, hΔ, hS, hW, hN, ⟨I⟩, hρ, hℓ, hn, Ba⟩ := h
  obtain ⟨ν₁, hp, hlim⟩ := theorem_F_weak ha hΔ hS hW hN I hρ hℓ hn Ba irCutoff
  have hΔ0 : 0 < s.D.Δ := lt_trans (by norm_num) s.D.hΔ
  have hΔ1 : 2 * s.D.Δ ≤ Module.finrank ℝ R3 := by
    rw [show Module.finrank ℝ R3 = 3 by simp]
    push_cast
    linarith [hΔ.Δ34]
  obtain ⟨μ, hμ⟩ := FracGauss.exists_fractional (E := R3) hΔ0 hΔ1
  refine ⟨ν₁, hp, fun χ b hb ht => ⟨?_, hlim χ b hb ht⟩⟩
  exact ⟨fun n => (μ.tilted fun φ => -action s.D.Δ ρ χ ha (b n) g m φ).map (CutMeas.Tm ρ ha),
    fun n => CutMeas.exists_cutoff ρ ha χ (hb n) hμ (Ba.gpos ha hℓ) m⟩


/-- 定理 1 的目标结论，等待具体的分析前提。 -/
def TheoremFDataFamily : Prop :=
  ∀ ρ : Mollifier R3, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, ∀ (a : ℝ) (ha : 0 < a),
        let Δ := (3 - ε) / 4
        HasTheoremFData Δ ρ ha
          (a ^ (-(3 - 4 * Δ)) * g) (a ^ (-(3 - 2 * Δ)) * μc g)

/-- 定理 2 的目标结论。 -/
def TheoremFLimitFamily : Prop :=
  ∀ ρ : Mollifier R3, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, ∀ (a : ℝ) (ha : 0 < a),
        let Δ := (3 - ε) / 4
        let gₐ := a ^ (-(3 - 4 * Δ)) * g
        let mₐ := a ^ (-(3 - 2 * Δ)) * μc g
        ∃ ν₁ : Measure (Field R3), IsProbabilityMeasure ν₁ ∧
          ∀ (χ : IRCutoff R3) (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop atTop →
            (∃ ν : ℕ → Measure (Field R3),
              ∀ n, IsCutoffMeasure Δ ρ χ ha (b n) gₐ mₐ (ν n)) ∧
            ∀ ν : ℕ → Measure (Field R3),
              (∀ n, IsCutoffMeasure Δ ρ χ ha (b n) gₐ mₐ (ν n)) → WeakLim ν atTop ν₁

theorem theoremFLimitFamily_of_data (h : TheoremFDataFamily) : TheoremFLimitFamily := by
  intro ρ
  obtain ⟨ε₀, hε₀, hex⟩ := h ρ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨g₁, g₂, μc, h₁, h₂, hdata⟩ := hex ε hε
  exact ⟨g₁, g₂, μc, h₁, h₂, fun g hg a ha => weak_limit_of_theoremFData (hdata g hg a ha)⟩

end ConformalPhi4.Flow.FC
