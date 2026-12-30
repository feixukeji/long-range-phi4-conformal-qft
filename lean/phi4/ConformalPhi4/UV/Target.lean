import ConformalPhi4.UV.Plans

/-! §8 的共同律。选取未归一化的参考律 μ，最终律是它在场乘以
t ε 下的推前。选定的参考轨道保留了点估计所需的同一个 PointCase。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC
open BMS
namespace UV

variable {σ : Mollifier R3}
/-- μ 在任意大的参考块长上都能由自治临界轨道实现。
区间及 ε 阈值可依赖于选取的块长。 -/
def Common (D : DCutoff) (M : NoiseBasis σ) (μ : ℝ → Law) :=
  ∀ L₀ : ℕ, ∃ Q : Plan M, L₀ ≤ Q.L ∧ ∃ U : Volume.PairPlan Q,
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Selected D Q U ε (μ ε)

end UV

/-- 在选取 ρ 之前一次确定参考核、归一化和极限律。 -/
def TheoremUVFamily : Prop :=
  ∃ (D : DCutoff) (t : ℝ → ℝ) (σ : Mollifier R3) (M : NoiseBasis σ) (μ : ℝ → UV.Law),
    UV.Shape D t ∧ UV.Common D M μ ∧
    ∀ ρ : Mollifier R3, ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
      UV.Window (scalingDimension ε) ρ (UV.amplify (t ε) (μ ε))

/-- 归一化律是同一个块长上的实际定理 D 极限，区间也一起传递。 -/
theorem TheoremUVFamily.realization (h : TheoremUVFamily) :
    ∃ ν : ℝ → UV.Law, (∀ ρ : Mollifier R3, ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
      UV.Window (scalingDimension ε) ρ (ν ε)) ∧
      ∀ L₀ : ℕ, ∃ L ≥ L₀, Odd L ∧ 3 ≤ L ∧ ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e,
        ∃ D : DCutoff, UV.Normalized D (scalingDimension ε) ∧
          UV.Reference D L (scalingDimension ε) (ν ε) := by
  obtain ⟨D,t,σ,M,μ,hs,hc,hw⟩ := h
  refine ⟨fun ε => UV.amplify (t ε) (μ ε),hw,fun l => ?_⟩
  obtain ⟨Q,hl,U,hq⟩ := hc l
  obtain ⟨_,_,_,ht⟩ := hs.amplitude
  refine ⟨Q.L,hl,Q.odd,by have := Q.L180; omega,?_⟩
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  filter_upwards [hq,Ioc_mem_nhdsGT (show (0:ℝ)<1/5 by norm_num)] with ε he hε
  obtain ⟨_,hp,hn⟩ := ht ε hε
  exact ⟨_,hn,he.reference.normalized Q.odd.pos hp⟩

end ConformalPhi4.Flow.FC
