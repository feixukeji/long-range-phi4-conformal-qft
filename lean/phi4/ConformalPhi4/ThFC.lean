/-
定理 F：固定最粗的场，对全部噪声积分。
-/
import ConformalPhi4.ThFB
import ConformalPhi4.EnX
import ConformalPhi4.Lemma157

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster

open Classical in
section

variable {s : SD} {v : VB s} {b : Sm}

/-- 引理 15.7 的结论：`𝒪` 的条件期望趋于 `c`。 -/
structure InsP (v : VB s) (𝒪 : Sm → ℝ) (So : Finset Blk) (c C θ : ℝ) : Prop where
  c0 : 0 ≤ c
  C0 : 0 ≤ C
  θ0 : 0 ≤ θ
  main : ∀ (Om : ℕ → Finset Pos) (V0 : Blk → Sm → ℝ), v.B.Dom So Om V0 → ∀ j K : ℕ, 1 ≤ j → K ≤ j → (∃ x₁ ∈ So, (up (L := s.L))^[K] x₁ ∈ act Om K) →
    ∀ Φ, v.B.Reg v.C₁ (tl s.L Om j) Φ → 0 < v.B.Zi Om V0 j Φ ∧ |v.B.ZO Om V0 𝒪 j Φ / v.B.Zi Om V0 j Φ - c| ≤ C * θ ^ K

variable (s) in
/-- 足够宽的截断（只用来引用正则性）。 -/
noncomputable def KF : SD.Cut s := K1 s 0 (by rw [norm_zero]; exact Nat.cast_nonneg _) (max ((s.L : ℝ) ^ (s.J + 1)) (s1 s * (s.L : ℝ) ^ s.J)) (le_max_left _ _)

lemma KF_H (S : SM v) : EH v (KF s) := ⟨S.N1, S.Am0, le_max_right _ _, S.hC⟩

variable (b) in
/-- 停止水平低的事件，`E` 为已揭示的胞腔。 -/
noncomputable def indE (p : Pos) (K : ℕ) (E : Finset (s.alg b).C) (σ : (s.alg b).C → Yc) : ℝ≥0∞ := if (up (L := s.L))^[K] ⟨0, p⟩ ∈ act ((s.alg b).Ω E σ) K then 0 else 1

lemma indE_meas (p : Pos) (K : ℕ) (E : Finset (s.alg b).C) : Measurable (indE b p K E) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have e : {σ : (s.alg b).C → Yc | (up (L := s.L))^[K] ⟨0, p⟩ ∈ act ((s.alg b).Ω E σ) K} = {_σ | ((up (L := s.L))^[K] ⟨0, p⟩ : Blk).lev = K} ∩ {σ | ((up (L := s.L))^[K] ⟨0, p⟩ : Blk).pos ∈ (s.alg b).Ω E σ K} := by
    ext σ; exact mem_act
  rw [e]
  exact (MeasurableSet.const _).inter (Ω_meas (A := s.alg b) E K _)

lemma indE_dep (p : Pos) (K : ℕ) (E : Finset (s.alg b).C) {σ τ : (s.alg b).C → Yc} (h : ∀ c ∈ E, σ c = τ c) : indE b p K E σ = indE b p K E τ := by
  unfold indE Alg.Ω; rw [bad_dep h]

/-- 条件期望再积分。 -/
lemma tow_ind (S : Strat (s.alg b).C) (p : Pos) (K : ℕ) {W : ((s.alg b).C → Yc) → ℝ≥0∞} (hW : Measurable W) {a e : ℝ≥0∞} (ha : a ≠ ⊤) (he : e ≠ ⊤) :
    ∫⁻ σ, (a + e * indE b p K (Ef S σ) σ) * (∫⋯∫⁻_(Ef S σ)ᶜ, W ∂fun _ => γY) σ ∂(Measure.pi fun _ => γY) = ∫⁻ σ, (a + e * indE b p K (Ef S σ) σ) * W σ ∂(Measure.pi fun _ => γY) := by
  have h1 := tower (S := S) (G := fun A σ => (a + e * indE b p K A σ) * W σ) (fun A => (((indE_meas p K A).const_mul e).const_add a).mul hW) (Fintype.card (s.alg b).C) ∅
  refine Eq.trans (lintegral_congr fun σ => ?_) h1.symm
  show (a + e * indE b p K (Ef S σ) σ) * (∫⋯∫⁻_(Ef S σ)ᶜ, W ∂fun _ => γY) σ = (∫⋯∫⁻_(Ef S σ)ᶜ, (fun τ => (a + e * indE b p K (Ef S σ) τ) * W τ) ∂fun _ => γY) σ
  have hi : indE b p K (Ef S σ) σ ≠ ⊤ := by unfold indE; split_ifs <;> simp
  rw [lmarginal, lmarginal, ← lintegral_const_mul' _ _ (ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top he hi⟩)]
  refine lintegral_congr fun y => ?_
  rw [indE_dep p K (Ef S σ) (σ := Function.updateFinset σ (Ef S σ)ᶜ y) (τ := σ) fun c hc => by
    rw [Function.updateFinset, dif_neg (by simpa using hc)]]

variable (v b) in
/-- 插入与权的乘积。 -/
noncomputable def WO (𝒪 : Sm → ℝ) (σ : (s.alg b).C → Yc) : ℝ≥0∞ := ENNReal.ofReal (v.κc * (𝒪 (b + ∑ c, s.D.Ic s.L c.1 (σ c).1) * v.Gu (b + ∑ c, s.D.Ic s.L c.1 (σ c).1)))

lemma WO_meas {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) : Measurable (WO v b 𝒪) :=
  (((hO.mul v.Gu_meas).comp (VB.sum_meas b)).const_mul _).ennreal_ofReal

/-- 一个构形处的条件期望。 -/
lemma cond_O (S : SM v) {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) (h0 : ∀ φ, 0 ≤ 𝒪 φ) (h1 : ∀ φ, 𝒪 φ ≤ 1) {So : Finset Blk} {c C θ : ℝ} (I : InsP v 𝒪 So c C θ)
    {p : Pos} (hp : (⟨0, p⟩ : Blk) ∈ So) {K : ℕ} (hK : 2 ≤ K) (hKJ : K ≤ s.J) (hSo : ∀ x ∈ So, x.lev = 0 ∧ ∀ i, |x.pos i - p i| ≤ (s.L : ℤ) ^ K) (σ : (s.alg b).C → Yc) :
    (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, WO v b 𝒪 ∂fun _ => γY) σ ≤ (ENNReal.ofReal (c + C * θ ^ K) + 1 * indE b p K (Ef (St b (KF s)) σ) σ) * (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, v.W0 b ∂fun _ => γY) σ ∧
    ENNReal.ofReal c * (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, v.W0 b ∂fun _ => γY) σ ≤ (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, WO v b 𝒪 ∂fun _ => γY) σ +
      (ENNReal.ofReal (C * θ ^ K) + ENNReal.ofReal c * indE b p K (Ef (St b (KF s)) σ) σ) * (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, v.W0 b ∂fun _ => γY) σ := by
  have hS : (St b (KF s)).nxt = (s.alg b).nxt := rfl
  set E := Ef (St b (KF s)) σ with hE
  set LZ := (∫⋯∫⁻_Eᶜ, v.W0 b ∂fun _ => γY) σ with hLZ
  set LO := (∫⋯∫⁻_Eᶜ, WO v b 𝒪 ∂fun _ => γY) σ with hLO
  have hc := I.c0; have hC := I.C0; have hθ := I.θ0
  have hε : 0 ≤ C * θ ^ K := by positivity
  have hle : LO ≤ LZ := lmarginal_mono (fun τ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (v.Gu_pos _).le (h1 _)) v.κ0.le)) σ
  by_cases hg : (up (L := s.L))^[K] ⟨0, p⟩ ∈ act ((s.alg b).Ω E σ) K
  · -- 好的情形
    have hi : indE b p K E σ = 0 := if_pos hg
    rw [hi, mul_zero, add_zero, mul_zero, add_zero]
    have hlev : Levels s.L (Ωf (St b (KF s)) σ) := lev_Ω E σ
    have hsub : So ⊆ mg s.L (Ωf (St b (KF s)) σ) 0 := fun x hx => by
      obtain ⟨a1, a2⟩ := hSo x hx
      have e : x = ⟨0, x.pos⟩ := Blk.ext a1 rfl
      rw [e]; exact lev_S hlev hK hg a2
    have hD : v.B.Dom So (Ωf (St b (KF s)) σ) v.V0 := ⟨hlev, v.V0n, fun x hx => by
      obtain ⟨h1, _, h3⟩ := mem_mg.1 hx
      exact v.V00 x h1 fun k => VB.child_Q b (S := St b (KF s)) (σ := σ) (i := 0) h3 k, hsub⟩
    obtain ⟨z1, z2⟩ := I.main _ _ hD s.J K (by omega) hKJ ⟨⟨0, p⟩, hp, hg⟩ _ (reg_Phi b (KF_H S) hS (σ := σ))
    set Φ := (SD.cpt (KF s) b).Phi (St b (KF s)) σ with hΦ
    set Z := v.B.Zi (Ωf (St b (KF s)) σ) v.V0 s.J Φ
    set ZO := v.B.ZO (Ωf (St b (KF s)) σ) v.V0 𝒪 s.J Φ
    have e1 : LZ = ENNReal.ofReal (v.κc * Z) := v.Zm_val b hS σ σ
    have e2 : LO = ENNReal.ofReal (v.κc * ZO) := ZO_val b v hS σ hO h0 h1
    have hk := v.κ0
    obtain ⟨z3, z4⟩ := abs_le.1 z2
    have z5 : ZO ≤ (c + C * θ ^ K) * Z := by rw [← div_le_iff₀ z1]; linarith
    have z6 : (c - C * θ ^ K) * Z ≤ ZO := by rw [← le_div_iff₀ z1]; linarith
    constructor
    · rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc v.κc * ZO ≤ v.κc * ((c + C * θ ^ K) * Z) := mul_le_mul_of_nonneg_left z5 hk.le
        _ = _ := by ring
    · rw [e1, e2, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hε]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      have := mul_le_mul_of_nonneg_left z6 hk.le
      linarith
  · have hi : indE b p K E σ = 1 := if_neg hg
    rw [hi, mul_one, mul_one]
    constructor
    · calc LO ≤ 1 * LZ := by rw [one_mul]; exact hle
        _ ≤ _ := mul_le_mul_left le_add_self _
    · refine le_trans (mul_le_mul_left ?_ _) le_add_self
      exact le_add_self

variable (v b) in
/-- 停止水平低的概率（未归一化）。 -/
noncomputable def bdm (p : Pos) (K : ℕ) : ℝ≥0∞ := ∫⁻ σ, indE b p K (Ef (St b (KF s)) σ) σ * v.W0 b σ ∂(μC (s := s) b)

/-- **固定最粗的场时的结论。** -/
theorem fix_O (S : SM v) {𝒪 : Sm → ℝ} (hO : Measurable 𝒪) (h0 : ∀ φ, 0 ≤ 𝒪 φ) (h1 : ∀ φ, 𝒪 φ ≤ 1) {So : Finset Blk} {c C θ : ℝ} (I : InsP v 𝒪 So c C θ)
    {p : Pos} (hp : (⟨0, p⟩ : Blk) ∈ So) {K : ℕ} (hK : 2 ≤ K) (hKJ : K ≤ s.J) (hSo : ∀ x ∈ So, x.lev = 0 ∧ ∀ i, |x.pos i - p i| ≤ (s.L : ℤ) ^ K) :
    ∫⁻ σ, WO v b 𝒪 σ ∂(μC (s := s) b) ≤ ENNReal.ofReal (c + C * θ ^ K) * ∫⁻ σ, v.W0 b σ ∂(μC (s := s) b) + bdm v b p K ∧
    ENNReal.ofReal c * ∫⁻ σ, v.W0 b σ ∂(μC (s := s) b) ≤ ∫⁻ σ, WO v b 𝒪 σ ∂(μC (s := s) b) + (ENNReal.ofReal (C * θ ^ K) * ∫⁻ σ, v.W0 b σ ∂(μC (s := s) b) + ENNReal.ofReal c * bdm v b p K) := by
  have hW := (v.W0_wt b).meas
  have hWO := WO_meas (v := v) (b := b) hO
  have t1 := tower (S := St b (KF s)) (G := fun _ => WO v b 𝒪) (fun _ => hWO) (Fintype.card (s.alg b).C) ∅
  have t2 := tower (S := St b (KF s)) (G := fun _ => v.W0 b) (fun _ => hW) (Fintype.card (s.alg b).C) ∅
  have key := fun σ => cond_O (b := b) S hO h0 h1 I hp hK hKJ hSo σ
  -- 可测性
  have sp : ∀ {a e : ℝ≥0∞}, ∫⁻ σ, (a + e * indE b p K (Ef (St b (KF s)) σ) σ) * v.W0 b σ ∂(μC (s := s) b) ≤ a * ∫⁻ σ, v.W0 b σ ∂(μC (s := s) b) + e * bdm v b p K := fun {a e} => by
    have m1 : Measurable fun σ => a * v.W0 b σ := hW.const_mul a
    have e1 : ∀ σ, (a + e * indE b p K (Ef (St b (KF s)) σ) σ) * v.W0 b σ = a * v.W0 b σ + e * (indE b p K (Ef (St b (KF s)) σ) σ * v.W0 b σ) := fun σ => by ring
    have m2 : Measurable fun σ => indE b p K (Ef (St b (KF s)) σ) σ * v.W0 b σ :=
      (Reveal.fin_meas (S := St b (KF s)) (f := fun E σ => indE b p K E σ) (fun E => indE_meas p K E) (Fintype.card (s.alg b).C) ∅).mul hW
    rw [lintegral_congr e1, lintegral_add_left m1, lintegral_const_mul _ hW, lintegral_const_mul _ m2]; exact le_rfl
  constructor
  · calc ∫⁻ σ, WO v b 𝒪 σ ∂(μC (s := s) b) = ∫⁻ σ, (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, WO v b 𝒪 ∂fun _ => γY) σ ∂(μC (s := s) b) := t1
      _ ≤ ∫⁻ σ, (ENNReal.ofReal (c + C * θ ^ K) + 1 * indE b p K (Ef (St b (KF s)) σ) σ) * (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, v.W0 b ∂fun _ => γY) σ ∂(μC (s := s) b) := lintegral_mono fun σ => (key σ).1
      _ = ∫⁻ σ, (ENNReal.ofReal (c + C * θ ^ K) + 1 * indE b p K (Ef (St b (KF s)) σ) σ) * v.W0 b σ ∂(μC (s := s) b) := tow_ind _ p K hW ENNReal.ofReal_ne_top ENNReal.one_ne_top
      _ ≤ _ := sp.trans (by rw [one_mul])
  · have h3 : ENNReal.ofReal c * ∫⁻ σ, v.W0 b σ ∂(μC (s := s) b) = ∫⁻ σ, ENNReal.ofReal c * (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, v.W0 b ∂fun _ => γY) σ ∂(μC (s := s) b) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
    have mO : Measurable fun σ => (∫⋯∫⁻_(Ef (St b (KF s)) σ)ᶜ, WO v b 𝒪 ∂fun _ => γY) σ :=
      Reveal.fin_meas (S := St b (KF s)) (f := fun E σ => (∫⋯∫⁻_Eᶜ, WO v b 𝒪 ∂fun _ => γY) σ) (fun E => hWO.lmarginal _) (Fintype.card (s.alg b).C) ∅
    rw [h3]
    refine (lintegral_mono fun σ => (key σ).2).trans ?_
    rw [lintegral_add_left mO, tow_ind _ p K hW ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    exact add_le_add (le_of_eq t1.symm) sp

end

end FC

end Flow

end ConformalPhi4
