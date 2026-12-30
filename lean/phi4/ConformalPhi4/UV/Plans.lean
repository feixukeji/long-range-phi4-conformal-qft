import ConformalPhi4.UV.Autonomous
import ConformalPhi4.UV.Cross
import ConformalPhi4.UV.Scalar
import ConformalPhi4.Point.Interval

/-! 保留定理 D 的同一条 Ward 轨道以及对所有临界初值的识别。
在磨光侧，选定 D、L、t 和 ρ 后同时选择所有正长度的数据。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC.UV
open BMS DCutoff Volume Limit Dynamics
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

variable {D : DCutoff} {ρ σ : Mollifier R3} {N : NoiseBasis ρ} {Q : Plan N}
  {ε : ℝ} {t : ℝ → ℝ} {ν : UV.Law}

/-- 参数留给共同选择的点估计。 -/
def Selected (D : DCutoff) (Q : Plan N) (U : PairPlan Q) (ε : ℝ) (ν : UV.Law) :=
  ∃ A : D.Dynamics Q ε, OnCritical A ν ∧
    ∃ (C B g m : ℝ) (F : Dynamics.Frame A g m C B),
      Nonempty (PointCase F U ν)

theorem Selected.reference {U : PairPlan Q} (h : Selected D Q U ε ν) :
    Reference D Q.L (scalingDimension ε) ν := by
  obtain ⟨A,ha,_,_,_,_,_,⟨d⟩⟩ := h
  obtain ⟨hs,hw⟩ := d.ward d.blockIdentity
  obtain ⟨a,b,m,h₁,h₂,h₃⟩ := A.interval
  exact ⟨d.data.moments.prob,hs,hw,a,b,m,h₁,h₂,
    fun g hg => ha g _ (h₃ g hg) (h₁.trans hg.1)⟩

theorem reference_plans (H : BMSEstimates) (hd : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : NoiseBasis ρ), ∀ᶠ L : ℕ in atTop, Odd L →
      ∃ Q : Plan N, Q.L = L ∧ ∃ U : PairPlan Q, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ν, Selected D Q U ε ν := by
  obtain ⟨ρ,N,K,_,K₂,_,J,_,L₀,hL,h⟩ := jointFamily_of_BMS H hd
  refine ⟨ρ,N,?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hl ho
  obtain ⟨P,hP,_,_,_,_,_,wide,U,C,hC,B,hB,f,S,M,a,Hf,r,l,hr,hl',e,he,hp⟩ := h L hl ho
  refine ⟨P,hP,U,?_⟩
  filter_upwards [Ioc_mem_nhdsGT he,Frame.mass_eventually D C U Hf hr hl'] with ε hε hm
  obtain ⟨ht,reg,gap,gaps,_,_,_,_,A,g₁,g₂,μc,hg,hg',ha⟩ := hp ε hε
  obtain ⟨g,hgi⟩ := exists_between hg'
  obtain ⟨_,_,F,ctx,mobile,floor,⟨ready,b₁,b₂,ν,_,_,hcommon⟩,law,⟨s⟩,⟨lin,_⟩,cal⟩ := ha g hgi
  have hg₀ := hg.trans hgi.1
  obtain ⟨d⟩ := hcommon g (μc g) F.critical hg₀
  let ward : WardCase F U ν := ⟨hd,hg₀,b₁,b₂,ready,ctx,mobile,floor,lin,law,d,
    f,Hf.test.compact,cal,hm ht ctx floor lin law⟩
  refine ⟨ν,A,?_,C,B,g,μc g,F,⟨⟨ward,wide,gap,gaps,reg,
    center_amplitude ready hg₀ ctx d floor lin law Hf hr s gaps,⟨S,M,a,Hf,r,hr,⟨s⟩⟩⟩⟩⟩
  intro u v huv hu
  exact (hcommon u v huv hu).some.isLimit

def SmoothWindow (D : DCutoff) (t : ℝ → ℝ) (P : Plan N) (ε : ℝ) :=
  ∃ (W : Thresholds P) (w : Weights), Ready W w ε ∧
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, ∃ O : Orbit P ε, O.g = g ∧ O.m = μc g ∧ O.S.D.g = t ε • D.bump

theorem Coherent.smoothWindow (h : Coherent D t N) (P : Plan N) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), SmoothWindow D t P ε := by
  obtain ⟨W⟩ := P.thresholds
  obtain ⟨w,hw⟩ := W.weights
  filter_upwards [P.eventually_small,hw] with ε he hW
  obtain ⟨d,hd,hg⟩ := h.2 ε he.range
  let S : Stage P ε := ⟨d,hd,he⟩
  obtain ⟨J,hJ⟩ := S.shells
  obtain ⟨g₁,g₂,μc,h₁,h₂,h₃⟩ := S.critical hJ
  exact ⟨W,w,hW,g₁,g₂,μc,h₁,h₂,fun g h =>
    ⟨⟨S,J,hJ,g,μc g,h₃ g h⟩,rfl,rfl,hg⟩⟩

/-- 以指定的参考形状给出定理 F 的入口。块长可取指定奇数的幂。 -/
theorem smooth_plans (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10)
    (h : Shape D t) (ρ : Mollifier R3) :
    ∃ N : NoiseBasis ρ, Matched D t N ∧
      ∀ᶠ L : ℕ in atTop, Odd L → ∃ P : Plan N, P.L = L ∧ ComparisonPlan P ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), SmoothWindow D t P ε ∧ ∀ O : Orbit P ε, O.Ten := by
  obtain ⟨N,hn⟩ := h.matched ρ
  refine ⟨N,hn,?_⟩
  filter_upwards [comparison_plans H₉ H₁₀ N] with L hl ho
  obtain ⟨P,hL,hp⟩ := hl ho
  exact ⟨P,hL,hp,(hn.1.smoothWindow P).and hp.orbit⟩

end ConformalPhi4.Flow.FC.UV
