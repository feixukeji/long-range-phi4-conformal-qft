import ConformalPhi4.BMSVolumeData

/-! 长程 φ⁴ 定理 F。把参数与临界轨道的 ε 邻域相交，在选择紫外长度之前固定耦合区间和临界质量。 -/
open Filter Topology Set
namespace ConformalPhi4.Flow.FC
open BMS

/-- 定理 1。附录 B 的估计给出整族定理 F 数据。 -/
theorem theoremFDataFamily_of_BMS : BMSEstimates → TheoremFDataFamily := by
  intro H ρ
  obtain ⟨N,P,hcrit⟩ := criticalFamily_of_BMS H ρ
  obtain ⟨B⟩ := P.thresholds
  obtain ⟨w,hw⟩ := B.weights
  obtain ⟨ε₀,h₀,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hcrit.and hw)
  refine ⟨ε₀,h₀,fun ε hε => ?_⟩
  obtain ⟨⟨S,J,hn,g₁,g₂,μc,h₁,h₂,hg⟩,ready⟩ := hs hε
  refine ⟨g₁,g₂,μc,h₁,h₂,fun g h a ha => ?_⟩
  exact ready.hasData ⟨S,J,hn,g,μc g,hg g h⟩ ha

/-- 定理 2。所有红外截断与正实截断序列的测度存在，且共享弱极限。 -/
theorem theoremFLimitFamily_of_BMS : BMSEstimates → TheoremFLimitFamily :=
  fun H => theoremFLimitFamily_of_data (theoremFDataFamily_of_BMS H)

end ConformalPhi4.Flow.FC
