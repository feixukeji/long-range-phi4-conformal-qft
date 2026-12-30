/-
同一个模型中取较低的最粗的水平：层 `> J` 的胞腔并入最粗的场。

* `SD.low`、`VB.low`、`SM.low`：把 `J` 与 `D` 换掉，其余不变；
* `Md.mrg`：合并映射，保持测度；`Md.lint`：积分的分解。
-/
import ConformalPhi4.NearE
import ConformalPhi4.MdlCov
import ConformalPhi4.EnR

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

/-- 换掉 `J` 与 `D`。 -/
def SD.low (s : SD) (J : ℕ) (Ds : Finset Pos) : SD := { s with J := J, Ds := Ds }

/-- 位势的数据与 `J`、`D` 无关。 -/
def VB.low {s : SD} (v : VB s) (J : ℕ) (Ds : Finset Pos) : VB (s.low J Ds) where
  P := v.P
  dφ := v.dφ
  B := v.B
  hN := v.hN
  fl := v.fl
  κ₀ := v.κ₀
  cP := v.cP
  R := v.R
  M₁ := v.M₁
  Mm := v.Mm
  aa := v.aa
  β := v.β
  C₁ := v.C₁
  ρρ := v.ρρ
  est := v.est
  R2 := v.R2
  sm := v.sm
  se := v.se
  g₀ := v.g₀
  A₀ := v.A₀
  g0 := v.g0
  gk := v.gk
  μk := v.μk
  ck := v.ck
  good := v.good
  Veq := v.Veq
  V0 := v.V0
  V0n := v.V0n
  V00 := v.V00
  cV := v.cV
  cV0 := v.cV0
  V0lo := v.V0lo
  σN := v.σN

lemma SM.low {s : SD} {v : VB s} (S : SM v) (J : ℕ) {Ds : Finset Pos} (hD : ∃ d₀, ∀ d ∈ Ds, d = d₀) : SM (v.low J Ds) where
  N1 := S.N1
  hAm := S.hAm
  hC := S.hC
  hκ := by
    have h := S.hκ
    have e : κκ (v.low J Ds) = κκ v := by
      have h1 : cg 0 (K0 (s.low J Ds)) = cg 0 (K0 s) := by
        have a1 : ∀ (s : SD) (b : Sm) (K : SD.Cut s), (SD.cpt K b).Hg = 216 * n1 s.D.ρ / s.D.ig := fun _ _ _ => rfl
        have a2 : ∀ (s : SD) (b : Sm) (K : SD.Cut s), (SD.cpt K b).HQ (SD.Ce s.N) = 576 * n1 s.D.ρ * SD.Ce s.N * (s.L : ℝ) ^ 2 / s.D.ig := fun _ _ _ => rfl
        have a3 : ∀ (s : SD) (b : Sm), (s.alg b).L = s.L := fun _ _ => rfl
        rw [cg, cg, CGg, CGg, a1, a1, a2, a2, a3, a3]; rfl
      unfold κκ kq
      rw [h1]; rfl
    rw [e]; exact h
  hD := hD

namespace Md

open Classical in
section

variable (m : Md) (J : ℕ) (Ds : Finset Pos)

/-- 低一级的数据。 -/
abbrev lo : SD := m.s.low J Ds

variable {J Ds}

lemma lo_Cl (hJ : J ≤ m.s.J) {c : Blk} (h : c ∈ (m.lo J Ds).Cl) : c ∈ m.s.Cl := by
  obtain ⟨h1, h2⟩ := (m.lo J Ds).mem_Cl.1 h
  exact m.s.mem_Cl.2 ⟨le_trans h1 hJ, h2⟩

lemma lo_iff {c : Blk} (h : c ∈ m.s.Cl) : c ∈ (m.lo J Ds).Cl ↔ c.lev ≤ J :=
  ⟨fun h1 => ((m.lo J Ds).mem_Cl.1 h1).1, fun h1 => (m.lo J Ds).mem_Cl.2 ⟨h1, (m.s.mem_Cl.1 h).2⟩⟩

variable (J Ds)

/-- 低层的胞腔。 -/
abbrev Cq := {c // c ∈ (m.lo J Ds).Cl}

/-- 合并。 -/
noncomputable def mrg (σ : m.Cq J Ds → Yc) (u : m.Om) : m.Om := (fun c => if h : c.1 ∈ (m.lo J Ds).Cl then σ ⟨c.1, h⟩ else u.1 c, u.2)

/-- 最粗的场（层 `> J`）。 -/
noncomputable def bJ (u : m.Om) : Sm := (m.s.D.GB m.K).I u.2 + ∑ c ∈ Finset.univ.filter (fun c : m.C => ¬ c.1.lev ≤ J), m.s.D.Ic m.s.L c.1 (u.1 c).1

lemma bJ_meas : Measurable (m.bJ J) :=
  ((m.s.D.GB m.K).I_meas.comp measurable_snd).add (Finset.measurable_sum _ fun c _ => (m.s.D.Ic_meas c.1).comp ((measurable_pi_apply c).comp measurable_fst).fst)

variable {J Ds}

lemma bJ_mrg (σ : m.Cq J Ds → Yc) (u : m.Om) : m.bJ J (m.mrg J Ds σ u) = m.bJ J u := by
  unfold bJ mrg
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  have h1 : c.1 ∉ (m.lo J Ds).Cl := fun h => (Finset.mem_filter.1 hc).2 ((m.lo_iff c.2).1 h)
  dsimp only
  rw [dif_neg h1]

/-- 场的分解。 -/
lemma φ_mrg (hJ : J ≤ m.s.J) (σ : m.Cq J Ds → Yc) (u : m.Om) : m.φ (m.mrg J Ds σ u) = Tot (s := m.lo J Ds) (m.bJ J u) σ := by
  unfold φ bJ Tot mrg
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : m.C => ¬ c.1.lev ≤ J)]
  congr 1
  · refine Finset.sum_congr rfl fun c hc => ?_
    have h1 : c.1 ∉ (m.lo J Ds).Cl := fun h => (Finset.mem_filter.1 hc).2 ((m.lo_iff c.2).1 h)
    dsimp only
    rw [dif_neg h1]
  · symm
    refine Finset.sum_bij (fun (c : m.Cq J Ds) _ => (⟨c.1, m.lo_Cl hJ c.2⟩ : m.C)) (fun c _ => ?_) (fun c _ c' _ h => ?_) (fun c hc => ?_) fun c _ => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h ((m.lo J Ds).mem_Cl.1 c.2).1⟩
    · exact Subtype.ext (congrArg (fun x : m.C => x.1) h)
    · have h1 : c.1.lev ≤ J := not_not.1 (Finset.mem_filter.1 hc).2
      exact ⟨⟨c.1, (m.lo_iff c.2).2 h1⟩, Finset.mem_univ _, rfl⟩
    · have e : (if h : c.1 ∈ (m.lo J Ds).Cl then σ ⟨c.1, h⟩ else u.1 ⟨c.1, m.lo_Cl hJ c.2⟩) = σ c := dif_pos c.2
      dsimp only
      exact congrArg (fun y : Yc => (m.s.D.Ic m.s.L c.1 y.1 : Sm)) e.symm

lemma mrg_meas : Measurable fun p : (m.Cq J Ds → Yc) × m.Om => m.mrg J Ds p.1 p.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun c => ?_) measurable_snd.snd
  by_cases h : c.1 ∈ (m.lo J Ds).Cl
  · have e : (fun p : (m.Cq J Ds → Yc) × m.Om => (if h : c.1 ∈ (m.lo J Ds).Cl then p.1 ⟨c.1, h⟩ else p.2.1 c)) = fun p => p.1 ⟨c.1, h⟩ := by funext p; rw [dif_pos h]
    show Measurable (fun p : (m.Cq J Ds → Yc) × m.Om => (if h : c.1 ∈ (m.lo J Ds).Cl then p.1 ⟨c.1, h⟩ else p.2.1 c))
    rw [e]; exact (measurable_pi_apply _).comp measurable_fst
  · have e : (fun p : (m.Cq J Ds → Yc) × m.Om => (if h : c.1 ∈ (m.lo J Ds).Cl then p.1 ⟨c.1, h⟩ else p.2.1 c)) = fun p => p.2.1 c := by funext p; rw [dif_neg h]
    show Measurable (fun p : (m.Cq J Ds → Yc) × m.Om => (if h : c.1 ∈ (m.lo J Ds).Cl then p.1 ⟨c.1, h⟩ else p.2.1 c))
    rw [e]; exact (measurable_pi_apply _).comp measurable_snd.fst

/-- 乘积测度的合并。 -/
lemma glue {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ → ι) (he : Function.Injective e) (p : ι → Prop) (hp : ∀ i, p i ↔ i ∈ Set.range e) {γ : Measure Yc} [IsProbabilityMeasure γ]
    (g : (κ → Yc) × (ι → Yc) → ι → Yc) (hg : Measurable g) (g1 : ∀ q k, g q (e k) = q.1 k) (g2 : ∀ q i, ¬ p i → g q i = q.2 i) :
    Measure.map g ((Measure.pi fun _ => γ).prod (Measure.pi fun _ => γ)) = Measure.pi fun _ => γ := by
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hS)]
  have e1 : g ⁻¹' (univ.pi S) = (univ.pi fun k => S (e k)) ×ˢ (univ.pi fun i => if p i then univ else S i) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun k => by rw [← g1]; exact h _, fun i => ?_⟩
      split_ifs with h1
      · trivial
      · rw [← g2 q i h1]; exact h i
    · rintro ⟨h1, h2⟩ i
      by_cases h3 : p i
      · obtain ⟨k, rfl⟩ := (hp i).1 h3
        rw [g1]; exact h1 k
      · rw [g2 q i h3]; have := h2 i; rwa [if_neg h3] at this
  rw [e1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have e2 : ∏ i, γ (if p i then univ else S i) = ∏ i ∈ Finset.univ.filter (fun i => ¬ p i), γ (S i) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : p i
    · rw [if_pos h, if_neg (not_not.2 h), measure_univ]
    · rw [if_neg h, if_pos h]
  have e3 : ∏ k, γ (S (e k)) = ∏ i ∈ Finset.univ.filter (fun i => p i), γ (S i) := by
    refine Finset.prod_bij (fun k _ => e k) (fun k _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp _).2 ⟨k, rfl⟩⟩) (fun k _ k' _ h => he h) (fun i hi => ?_) fun _ _ => rfl
    obtain ⟨k, hk⟩ := (hp i).1 (Finset.mem_filter.1 hi).2
    exact ⟨k, Finset.mem_univ _, hk⟩
  rw [e2, e3, Finset.prod_filter_mul_prod_filter_not]

/-- **合并映射保持测度。** -/
theorem mrg_mp (hJ : J ≤ m.s.J) : MeasurePreserving (fun p : (m.Cq J Ds → Yc) × m.Om => m.mrg J Ds p.1 p.2) ((Measure.pi fun _ => γY).prod m.P) m.P := by
  refine ⟨m.mrg_meas, ?_⟩
  -- 先合并胞腔
  set g : (m.Cq J Ds → Yc) × (m.C → Yc) → m.C → Yc := fun q c => if h : c.1 ∈ (m.lo J Ds).Cl then q.1 ⟨c.1, h⟩ else q.2 c with hg
  have hgm : Measurable g := by
    have := (m.mrg_meas (J := J) (Ds := Ds)).fst.comp (measurable_id.prodMap (measurable_id.prodMk (measurable_const (a := (0 : Xc)))) : Measurable fun q : (m.Cq J Ds → Yc) × (m.C → Yc) => (q.1, (q.2, (0 : Xc))))
    exact this
  have h1 : Measure.map g ((Measure.pi fun _ => γY).prod (Measure.pi fun _ => γY)) = Measure.pi fun _ => γY :=
    glue (fun c : m.Cq J Ds => (⟨c.1, m.lo_Cl hJ c.2⟩ : m.C)) (fun c c' h => Subtype.ext (congrArg (fun x : m.C => x.1) h)) (fun c => c.1 ∈ (m.lo J Ds).Cl)
      (fun c => ⟨fun h => ⟨⟨c.1, h⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; exact k.2⟩) g hgm (fun q k => by rw [hg]; dsimp only; rw [dif_pos k.2]) fun q i h => by rw [hg]; dsimp only; rw [dif_neg h]
  have h2 : MeasurePreserving g ((Measure.pi fun _ => γY).prod (Measure.pi fun _ => γY)) (Measure.pi fun _ => γY) := ⟨hgm, h1⟩
  have h3 := (h2.prod (MeasurePreserving.id (stdγ ℕ))).comp ((measurePreserving_prodAssoc (Measure.pi fun _ : m.Cq J Ds => γY) (Measure.pi fun _ : m.C => γY) (stdγ ℕ)).symm MeasurableEquiv.prodAssoc)
  exact h3.map_eq

/-- 对外层噪声与低层噪声依次积分。 -/
theorem lint (hJ : J ≤ m.s.J) {F : m.Om → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂m.P = ∫⁻ u, ∫⁻ σ, F (m.mrg J Ds σ u) ∂(μC (s := m.lo J Ds) (m.bJ J u)) ∂m.P := by
  have h := (m.mrg_mp (Ds := Ds) hJ).lintegral_comp hF
  exact h.symm.trans (lintegral_prod_symm (fun p : (m.Cq J Ds → Yc) × m.Om => F (m.mrg J Ds p.1 p.2)) (hF.comp m.mrg_meas).aemeasurable)

end

end Md

end FC

end Flow

end ConformalPhi4
