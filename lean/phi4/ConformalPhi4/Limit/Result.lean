import ConformalPhi4.Limit.Proposition61
import ConformalPhi4.Volume.Interface

/-! C 线第二轮乙。相同的临界轨道、去体积律和观测量供命题 4.1、6.1
及抽象 Convergence 使用。参数选择只用 BMSEstimates，标记的四条估计由 B 提供。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Limit
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Volume
open Abstract (lap HasExp)
variable {ρ : Mollifier R3} {N : BMS.NoiseBasis ρ} {P : BMS.Plan N} {D : DCutoff}
  {K ε g μ : ℝ} {A : D.Dynamics P ε} {ν : Law}

lemma RegularFields.measurable_defect {r : ResponseFields} (h : RegularFields r)
    (D : DCutoff) (Λ : ℝ) : Measurable (defectPoint D Λ r) := by
  have hm : Measurable fun p : E3 × E3 => D.u (euclid (p.1-p.2)) * r.Q p :=
    (D.u_cont.measurable.comp (euclid.continuous.measurable.comp
      (measurable_fst.sub measurable_snd))).mul h.pair.1
  have hu : Measurable (defect D r) := h.act.1.add
    ((hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _)
  have hb : Continuous (barePoint Λ) := (continuous_const_smul Λ).comp euclid.symm.continuous
  exact (hu.comp hb.measurable).const_mul _

/-- 给定初值时，对接抽象定理所需的实际两级律以及同一列 γ 上的截断恒等式。 -/
structure LimitData (A : D.Dynamics P ε) (g μ : ℝ) (ν : Law) where
  cut : ℕ → ℕ → ℕ → Law
  vol : ℕ → ℕ → Law
  gaussian : ℕ → ℕ → ℕ → Measure Sm
  law : ∀ n m q, D.Gaussian (BMS.scalingDimension ε) P.L (n+m) q (gaussian n m q)
  witness : ∀ n m q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (cut n m q)
  first : ∀ n m, IsProbabilityMeasure (vol n m) ∧ WeakLim (cut n m) atTop (vol n m)
  moments : MomentLimit vol ν
  ward : ∀ f : Test, HasCompactSupport f → Proposition61 D P.L (BMS.scalingDimension ε) f vol
    (fieldsAt D (BMS.scalingDimension ε) g μ P.L gaussian f)

theorem LimitData.isLimit (h : LimitData A g μ ν) :
    D.IsLimit (BMS.scalingDimension ε) g μ P.L ν :=
  ⟨h.cut,h.vol,h.witness,h.first,h.moments.prob,h.moments.weak⟩

def LimitData.convergence (h : LimitData A g μ ν) {X Y V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : Abstract.WardInput X Y V P.L (BMS.scalingDimension ε) ε)
    (hd : w.dilW = dilW h.vol (BMS.scalingDimension ε))
    (hs : w.specialW = specialW h.vol (BMS.scalingDimension ε)) :
    Abstract.Convergence w ν := h.moments.convergence w hd hs

def JointConclusion (A : D.Dynamics P ε) : Prop :=
  Abstract.Range P.L (BMS.scalingDimension ε) ε ∧
  ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ) (ν : Law),
    0 < g₁ ∧ g₁ < g₂ ∧ IsProbabilityMeasure ν ∧ HasExp ν ∧
    (∀ g ∈ Set.Ioo g₁ g₂, A.Critical g (μc g) ∧
      D.IsLimit (BMS.scalingDimension ε) g (μc g) P.L ν ∧ Nonempty (LimitData A g (μc g) ν)) ∧
    (∀ R M : ℝ, 0 ≤ M → ∃ B, FamilyBound A R M B) ∧ FamilyLimit A (lap ν) ∧
    ∀ S, Tests S → ∀ δ > (0:ℝ), ∃ l : ℕ, ∀ (g μ : ℝ), A.Critical g μ → 0 < g →
      ∀ n ≥ l, ∀ m ≥ l, ∀ u : ℕ → Law,
        (∀ q, D.IsCut (BMS.scalingDimension ε) g μ P.L n m q (u q)) →
        ∀ f ∈ S, |volTransform u f - lap ν f| < δ

theorem Input.result (h : Input D P) (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))
    (b₁ : Boosted P 27) (b₂ : Boosted P 81) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, JointConclusion A := by
  filter_upwards [h.isLimit hm hK hl hw hw',h.single,h.proposition61 hm hK hl hw hw' b₁ b₂,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/5)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with ε hi hs hd hε
  intro A
  obtain ⟨g₁,g₂,μc,ν,h₁,h₂,hp,he,hc,hb,hz⟩ := hi A
  refine ⟨⟨P.L1,A.S.small.range.1,hε.le,rfl⟩,g₁,g₂,μc,ν,h₁,h₂,hp,he,?_,hb,hz,
    fun _ ht => hz.uniform hb hs ht⟩
  intro g hg
  obtain ⟨hc,hi⟩ := hc g hg
  refine ⟨hc,hi,?_⟩
  obtain ⟨u,z,hu,hw,_,hw'⟩ := hi
  choose γ hγ using fun n m q => D.exists_gaussian (BMS.scalingDimension ε) P.odd.pos (n+m) q
  exact ⟨⟨u,z,γ,hγ,hu,hw,hz.moments hb hs hc (h₁.trans hg.1) hu hw hp hw',
    hd A g _ hc (h₁.trans hg.1) γ hγ u hu z hw⟩⟩

/-- 在甲乙合并的参数上，甲的 Input 字段由已证的 limit_input 消去。 -/
theorem result_of_mark (hm : MarkInput D P K) (hK : 0 ≤ K)
    (hl : 513*K < (P.L:ℝ)^Abstract.η) (hw : P.atWeight 10) (hw' : P.atWeight (10+4))
    (b₁ : Boosted P 27) (b₂ : Boosted P 81) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ A : D.Dynamics P ε, JointConclusion A :=
  (limit_input b₁ b₂ D).result hm hK hl hw hw' b₁ b₂

/-- K 先于 L，ε₀ 先于检验函数、各截断和初值区间内的 g。
保留对选定 P 的 MarkInput，便于 B 在同一参数上实例化。 -/
theorem limit_family_of_BMS (H : BMS.BMSEstimates) (hD : ∃ x, D.g x ≠ 0) :
    ∃ (ρ : Mollifier R3) (N : BMS.NoiseBasis ρ), ∀ K : ℝ, 0 ≤ K →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ L ≥ L₀, Odd L →
    ∃ P : BMS.Plan N, P.L = L ∧ P.atWeight 10 ∧ P.atWeight (10+4) ∧
      Boosted P 27 ∧ Boosted P 81 ∧ (MarkInput D P K →
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Set.Ioc 0 ε₀, ∃ A : D.Dynamics P ε, JointConclusion A) := by
  obtain ⟨ρ,N,hu⟩ := DCutoff.uniform hD
  obtain ⟨_,_,hp⟩ := periodic_plans H N
  refine ⟨ρ,N,fun K hK => ?_⟩
  have hlarge : ∀ᶠ L : ℕ in atTop, 513*K < (L:ℝ)^Abstract.η :=
    ((tendsto_rpow_atTop (by norm_num [Abstract.η] : 0 < Abstract.η)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨l,hl⟩ := eventually_atTop.mp (hp.and hlarge)
  refine ⟨max l 3,le_max_right _ _,fun L hL ho => ?_⟩
  obtain ⟨h,ht⟩ := hl L ((le_max_left _ _).trans hL)
  obtain ⟨P,hPL,h₁,h₂,h₃,h₄,_⟩ := h ho
  have hh : P.atWeight (10+4) := by norm_num; exact h₂
  rw [← hPL] at ht
  refine ⟨P,hPL,h₁,hh,h₃,h₄,fun hm => ?_⟩
  obtain ⟨e,he,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hu.dynamics P).and (result_of_mark hm hK ht h₁ hh h₃ h₄))
  refine ⟨e,he,fun ε hε => ?_⟩
  obtain ⟨⟨A⟩,ha⟩ := h hε
  exact ⟨A,ha A⟩

end
end ConformalPhi4.Limit
