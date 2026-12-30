import ConformalPhi4.BMS.Results
import ConformalPhi4.BMS.Normalized

open MeasureTheory Set
open scoped SchwartzMap
namespace ConformalPhi4
open Flow.FC

/-- Assembly with the two jet orders supplied separately. -/
theorem main_of_BMS : BMS.BMSEstimatesOrder 9 → BMS.BMSEstimatesOrder 10 → MainStatement :=
  fun h9 h10 =>
    Flow.FC.main_of_parts Flow.FC.pointCases (Flow.FC.theoremUVFamily_of_BMS h9 h10)

/-- Theorem 1.1, including arbitrary positive sequences of cutoff lengths,
the nearest-neighbor estimate and all Schwartz exponential moments. -/
theorem mainWithBounds :
    ∃ (ν : ℝ → UV.Law) (S : ℝ → UV.Correlations) (e : ℝ), 0 < e ∧
      (∀ ε ∈ Ioc 0 e, IsProbabilityMeasure (ν ε) ∧
        UV.Conclusions ((3-ε)/4) (ν ε) (S ε) ∧ (∀ n, LocallyIntegrable (S ε n)) ∧
        NearestNeighborBound ((3-ε)/4) (S ε) ∧
        ∀ f : 𝓢(R3,ℝ), Integrable (fun φ => Real.exp (φ f)) (ν ε)) ∧
      ∀ ρ : Mollifier R3, ∃ a > (0 : ℝ), a ≤ e ∧
        ∀ ε ∈ Ioc 0 a, UV.Window ((3-ε)/4) ρ (ν ε) := by
  classical
  obtain ⟨D,t,σ,M,μ,hs,h,hw⟩ := theoremUVFamily
  obtain ⟨e,he,hp⟩ := h.normalizedPoints hs
  let S : ℝ → UV.Correlations := fun ε =>
    if hε : ε ∈ Ioc 0 e then (hp ε hε).choose else fun _ _ => 0
  refine ⟨fun ε => UV.amplify (t ε) (μ ε),S,e,he,fun ε hε => ?_,fun ρ => ?_⟩
  · simp only [S,dif_pos hε]
    exact (hp ε hε).choose_spec
  · obtain ⟨a,ha,hw'⟩ := hw ρ
    exact ⟨min a e,lt_min ha he,min_le_right ..,fun ε hε =>
      hw' ε ⟨hε.1,hε.2.trans (min_le_left ..)⟩⟩

/-- Theorem 1.1 in the terminology of Statement.lean. -/
theorem main : MainStatement := by
  obtain ⟨ν,S,e,_,h,hw⟩ := mainWithBounds
  refine ⟨ν,S,fun ρ => ?_⟩
  obtain ⟨a,ha,hae,hρ⟩ := hw ρ
  refine ⟨a,ha,fun ε hε => ?_⟩
  obtain ⟨hi,hn,hc,hm,hg⟩ := (h ε ⟨hε.1,hε.2.trans hae⟩).2.1
  exact ⟨(hρ ε hε).conjecture hi hn,hc,hm,hg⟩

end ConformalPhi4
