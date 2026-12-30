import ConformalPhi4.TheoremDWard
import ConformalPhi4.TheoremDPointStatement
import ConformalPhi4.Point.Orthogonal
import ConformalPhi4.Point.Correlations

/-! 不经空间截断，由共同的 Ward 极限推出包括 O(3) 在内的全部
场不变性和矩确定性。点密度一旦存在即满足全局共形协变。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Limit
open Flow Flow.FC Flow.FC.DCutoff BMS Volume
variable {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g μ B C : ℝ} {A : D.Dynamics P ε}
  {U : PairPlan P} {F : Dynamics.Frame A g μ C B} {ν : Law}
  {S : ∀ n : ℕ, (Fin n → R3) → ℝ}

theorem MomentLimit.lapBound {z : ℕ → ℕ → Law} (h : MomentLimit z ν) : LapBound ν := by
  intro R M hM
  obtain ⟨B,_,hb⟩ := h.bounds R M hM
  exact ⟨B,fun f hf => (hb f hf).1⟩

theorem LimitData.invariance (d : LimitData A g μ ν) (hg : 0 < g)
    (hs : DScale (scalingDimension ε) ν) (hw : DExpWard (scalingDimension ε) ν) :
    IsScaleInvariantField (scalingDimension ε) ν := by
  have := d.moments.prob
  have ht := Point.translation P.odd.pos hg d.isLimit
  have hr := Point.reflection P.odd.pos hg d.isLimit
  refine ⟨fun a n f k hk => (ht a).law (f := f) ?_,
    fun R n f k hk => (Point.orthogonal ht hw d.moments.lapBound hr R).law (f := f) ?_,?_⟩
  · intro i; ext x; exact hk i x
  · intro i; ext x; exact hk i x
  intro r hr n f k hk
  exact hs r hr n f k (by simpa using hk)

theorem WardCase.invariance (d : WardCase F U ν) :
    IsScaleInvariantField (scalingDimension ε) ν :=
  d.data.invariance d.positive (d.ward d.blockIdentity).1 (d.ward d.blockIdentity).2

theorem WardCase.determined (d : WardCase F U ν) : MomentDetermined ν := by
  have := d.data.moments.prob
  exact Determined.momentDetermined d.data.moments.exp

theorem WardCase.conformal (d : WardCase F U ν) (h : HasPointwiseCorrelations ν S) :
    GloballyConformal (scalingDimension ε) S := by
  have hw := (d.ward d.blockIdentity).2
  have hd : ExpWardData (scalingDimension ε) ν S := ⟨h,d.invariance,hw.1,hw.2⟩
  exact hd.scalingLimitData.globallyConformal (by simp)

theorem WardCase.even (d : WardCase F U ν) : Point.Invariant ν Point.flipTest :=
  Point.even_law P.odd.pos d.positive d.data.isLimit

theorem WardCase.schwartz (d : WardCase F U ν) :
    (∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) ∧
    ∀ (n : ℕ) (f : Fin n → Test), Integrable (fun φ => ∏ i, φ (f i)) ν := by
  have := d.data.moments.prob
  have hd : 0 ≤ scalingDimension ε := by linarith [dim_lower A]
  have h := d.data.moments
  have hs := (d.ward d.blockIdentity).1
  exact ⟨Point.exp_integrable hd hs h.exp h.lapBound,
    fun _ f => (Point.prod_moments hd hs h.exp h.lapBound f).1⟩

theorem WardCase.points (d : WardCase F U ν)
    (he : Point.FiniteDensities (scalingDimension ε) d.data.vol) :
    ∃ S, HasPointwiseCorrelations ν S ∧ GloballyConformal (scalingDimension ε) S ∧
      NearestNeighborBound (scalingDimension ε) S := by
  obtain ⟨S,hc,hb⟩ := Point.correlations d.data.moments (d.ward d.blockIdentity).1
    d.data.moments.lapBound d.even (by linarith [dim_lower A]) (by linarith [dim_upper A]) he
  exact ⟨S,hc,d.conformal hc,hb⟩

end ConformalPhi4.Limit

namespace ConformalPhi4.Flow.FC
open DCutoff Volume BMS Limit

/-- 同一极限的对称性与矩确定性，对核不要求归一化。 -/
theorem theoremDSymmetryFamily_of_BMS (H : BMSEstimates) :
    ∀ D : DCutoff, (∃ x, D.g x ≠ 0) → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀,
        let Δ := (3 - ε) / 4
        ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
          0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧
          (∀ g ∈ Ioo g₁ g₂, D.IsLimit Δ g (μc g) L ν) ∧
          DScale Δ ν ∧ DExpWard Δ ν ∧ IsScaleInvariantField Δ ν ∧ MomentDetermined ν ∧
          (∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν) ∧
          (∀ (n : ℕ) (f : Fin n → Test), Integrable (fun φ => ∏ i, φ (f i)) ν) ∧
          ∀ S, HasPointwiseCorrelations ν S → GloballyConformal Δ S := by
  intro D hn
  obtain ⟨ρ,N,L₀,hL,h⟩ := wardInterval_of_BMS H hn
  refine ⟨L₀,hL,fun L hl ho => ?_⟩
  obtain ⟨P,hP,e,he,hs⟩ := h L hl ho
  subst L
  refine ⟨e,he,fun ε hε => ?_⟩
  obtain ⟨U,C,B,A,g₁,g₂,μc,ν,hg,hg',hp,_,ha⟩ := hs ε hε
  obtain ⟨g₀,h₀⟩ := exists_between hg'
  obtain ⟨F,⟨d⟩⟩ := ha g₀ h₀
  obtain ⟨hd,hw⟩ := d.ward d.blockIdentity
  refine ⟨g₁,g₂,μc,ν,hg,hg',hp,fun g hgi => ?_,hd,hw,d.invariance,d.determined,
    d.schwartz.1,d.schwartz.2,fun _ hc => d.conformal hc⟩
  obtain ⟨_,⟨u⟩⟩ := ha g hgi
  exact u.data.isLimit

end ConformalPhi4.Flow.FC
