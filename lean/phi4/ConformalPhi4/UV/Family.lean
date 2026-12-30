import ConformalPhi4.UV.Marked.Ratio
import ConformalPhi4.UV.Main
import ConformalPhi4.UV.Prefix.Expansion

/-! §8.2 及定理 1.1。所有临界区间在 a、χ 之前固定，
所有参考律在 ρ 之前固定。 -/
open MeasureTheory Filter Topology Set
namespace ConformalPhi4.Flow.FC
namespace UV
open BMS DCutoff
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

variable {D : DCutoff} {t : ℝ → ℝ} {ρ σ : Mollifier R3}
  {N : NoiseBasis ρ} {M : NoiseBasis σ} {P : Plan N} {Q : Plan M}

def CutoffEstimates (D : DCutoff) (t : ℝ → ℝ) : Prop :=
  ∀ {ρ : Mollifier R3} {N : NoiseBasis ρ}, Matched D t N →
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N,
      P.L = L → ComparisonPlan P → PolymerComparison D t P ∧ MarkedEstimates D t P

def Available (D : DCutoff) (M : NoiseBasis σ) :=
  ∀ᶠ L : ℕ in atTop, Odd L →
    ∃ Q : Plan M, Q.L = L ∧ ∃ U : Volume.PairPlan Q, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ν, Selected D Q U ε ν

theorem expansion_of_selected {U : Volume.PairPlan Q}
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ν, Selected D Q U ε ν) : FiniteExpansion D Q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨d⟩⟩ := h.exists
  exact finiteExpansion_of_boosted D d.boosted d.boosted'

/-- 参考侧只用同一整数的正幂，因此无需比较末步的不同截断。 -/
theorem common_of_powers (hd : ∃ x, D.g x ≠ 0) (hav : Available D M) : ∃ μ, Common D M μ := by
  classical
  obtain ⟨l,hl⟩ := eventually_atTop.mp hav
  let L := 2*l+1
  have ho : Odd L := ⟨l,rfl⟩
  have hu := hl L (by unfold L; omega)
  obtain ⟨Q,hQ,U,hq⟩ := hu ho
  let μ ε := if he : ∃ v, Selected D Q U ε v then he.choose else (0:Law)
  have hm : ∀ᶠ ε in 𝓝[>] (0:ℝ), Selected D Q U ε (μ ε) := by
    filter_upwards [hq] with ε he
    unfold μ; rw [dif_pos he]; exact he.choose_spec
  refine ⟨μ,fun L₀ => ?_⟩
  have hL : 1 < L := hQ ▸ (show 1 < Q.L by have := Q.L180; omega)
  obtain ⟨k,hk,hw⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt hL).eventually_ge_atTop (max l L₀))).exists
  obtain ⟨Q',he,U',h'⟩ := (hl _ ((le_max_left ..).trans hw)) ho.pow
  have hx := expansion_of_selected hq
  have hx' := expansion_of_selected h'
  have hpow : Q'.L = Q.L^k := by rw [hQ,he]
  refine ⟨Q',he.symm ▸ (le_max_right ..).trans hw,U',?_⟩
  filter_upwards [hm,h',hx.compare hd hx' hk hpow] with ε hμ hν hc
  obtain ⟨ν,hν⟩ := hν
  obtain ⟨A,ha,_⟩ := hμ
  have eq : μ ε = ν := by
    obtain ⟨A',ha',_⟩ := hν
    exact hc A A' _ _ ha ha'
  rw [eq]; exact hν

theorem reference_of_nine (H₉ : BMSEstimatesOrder 9) (hd : ∃ x, D.g x ≠ 0) :
    ∃ (σ : Mollifier R3) (M : NoiseBasis σ) (μ : ℝ → Law), Common D M μ := by
  obtain ⟨σ,M,h⟩ := reference_plans (bmsEstimatesOrder_nine_iff.mp H₉) hd
  exact ⟨σ,M,common_of_powers hd h⟩

variable {μ : ℝ → Law}

theorem Common.windows (h : Common D M μ) (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10) (hs : Shape D t)
    (hcut : CutoffEstimates D t) (ρ : Mollifier R3) :
    ∃ e > (0:ℝ), ∀ ε ∈ Ioc 0 e, Window (scalingDimension ε) ρ (amplify (t ε) (μ ε)) := by
  obtain ⟨N,hN,hp⟩ := smooth_plans H₉ H₁₀ hs ρ
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hp.and (hcut hN))
  obtain ⟨Q,hle,U,hq⟩ := h l
  obtain ⟨h₁,h₂⟩ := hl Q.L hle
  obtain ⟨P,hP,hplan,_⟩ := h₁ Q.odd
  obtain ⟨hb,hm⟩ := h₂ P hP hplan
  have hx := expansion_of_selected (D := D) (Q := Q) (U := U) (hq.mono fun _ hs => ⟨_,hs⟩)
  have hu := hm.window U hP hs hN hplan hb hx
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  filter_upwards [hq,hu] with ε he hs using hs _ he

theorem Common.family (h : Common D M μ) (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10) (hs : Shape D t)
    (hc : CutoffEstimates D t) : TheoremUVFamily :=
  ⟨D,t,σ,M,μ,hs,h,h.windows H₉ H₁₀ hs hc⟩

end
end UV

open BMS

def UVEstimates : Prop :=
  ∀ {D : DCutoff} {t : ℝ → ℝ}, UV.Shape D t → UV.CutoffEstimates D t

theorem theoremUVFamily_of_estimates (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10) (E : UVEstimates) : TheoremUVFamily := by
  obtain ⟨D,t,hs⟩ := UV.exists_shape
  obtain ⟨σ,M,μ,hm⟩ := UV.reference_of_nine H₉ hs.nonzero
  exact hm.family H₉ H₁₀ hs (E hs)

/-- 用正实外源比较有限体积即可。两个前提都只要求同一方案 P。 -/
def LaplaceEstimates : Prop :=
  ∀ {D : DCutoff} {t : ℝ → ℝ}, UV.Shape D t →
    ∀ {ρ : Mollifier R3} {N : NoiseBasis ρ}, UV.Matched D t N →
    ∀ᶠ L : ℕ in atTop, ∀ P : Plan N, P.L = L → ComparisonPlan P →
      UV.PolymerComparison D t P ∧ UV.Marked.RealEstimates D t P

theorem LaplaceEstimates.sufficient (h : LaplaceEstimates) : UVEstimates := by
  intro D t hs ρ N hn
  filter_upwards [h hs hn] with L hl P he hp
  obtain ⟨hb,hm⟩ := hl P he hp
  exact ⟨hb,hm.marked⟩

theorem theoremUVFamily_of_laplace (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10)
    (h : LaplaceEstimates) : TheoremUVFamily :=
  theoremUVFamily_of_estimates H₉ H₁₀ h.sufficient

theorem main_of_estimates (H₉ : BMSEstimatesOrder 9) (H₁₀ : BMSEstimatesOrder 10) (E : UVEstimates)
    (hp : PointCaseConclusions) : MainStatement :=
  main_of_parts hp (theoremUVFamily_of_estimates H₉ H₁₀ E)

end ConformalPhi4.Flow.FC
