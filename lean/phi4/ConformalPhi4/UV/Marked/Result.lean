import ConformalPhi4.UV.Marked.Last
import ConformalPhi4.UV.Bulk.Comparison
import ConformalPhi4.UV.Family

/-! §8 检验函数比较与紫外极限。标记估计本身只需九阶输入，
两条轨道的逼近是 RealEstimates 内部的条件。 -/
open Filter Topology
namespace ConformalPhi4.Flow.FC
open BMS

namespace UV.Marked

theorem realEstimates (H₉ : BMSEstimatesOrder 9)
    {D : DCutoff} {t : ℝ → ℝ} (hs : Shape D t) {ρ : Mollifier R3} {N : NoiseBasis ρ} :
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P → RealEstimates D t P := by
  filter_upwards [real_of_lastScale (N := N) H₉ hs] with L hl P he hp
  exact hl P he hp (lastScale D t hp)

theorem realEstimates_of_BMS (H₉ : BMSEstimatesOrder 9) (_H₁₀ : BMSEstimatesOrder 10)
    {D : DCutoff} {t : ℝ → ℝ} (hs : Shape D t) :
    ∀ {ρ : Mollifier R3} {N : NoiseBasis ρ}, Matched D t N →
      ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P → RealEstimates D t P :=
  fun _ => realEstimates H₉ hs

end UV.Marked

theorem laplaceEstimates_of_BMS (H₉ : BMSEstimatesOrder 9) : LaplaceEstimates := by
  intro D t hs ρ N _
  filter_upwards [UV.Marked.realEstimates (N := N) H₉ hs] with L hl P he hp
  exact ⟨UV.polymerComparison D t hp,hl P he hp⟩

theorem theoremUVFamily_of_BMS (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10) :
    TheoremUVFamily :=
  theoremUVFamily_of_laplace H₉ H₁₀ (laplaceEstimates_of_BMS H₉)

end ConformalPhi4.Flow.FC
