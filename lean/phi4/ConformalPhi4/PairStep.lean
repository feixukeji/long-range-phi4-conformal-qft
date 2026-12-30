/-
两组数据下的一步映射之差（引理 14.2(b) 的证明中，关于聚合物活动度的部分）。

`nextK` 是附录 B 的 B9、B10、B12 的 `ℰ(S(K), F₀, F₁)`：对涨落场积分、重新分块、抽取。两组数据
（涨落场 `ζ_b`、势 `V_b`、`Ṽ_b`、抽取函数 `F_b`、活动度 `K_b`，`b ∈ {0, 1}`）放在同一个概率空间上。
`TwoHyp` 列出每个因子的界：两组数据各自的界（附录 B）与它们之差的界（`1/τ` 倍）。
结论：`nextK` 之差的范数不超过数值界 `kNew` 的 `2/τ` 倍。
-/
import ConformalPhi4.ModelN
import ConformalPhi4.JetAlt
import ConformalPhi4.Lemma156

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetN Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice ActBound IterDiff Jet Ins

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  {L : ℕ}

/-- 一步映射中的活动度（附录 B 的 `ℰ(S(K), F₀, F₁)(Z)`）。 -/
noncomputable def nextK (L : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → 𝔽)
    (V Vt : Blk → 𝔽 → ℝ) (Fn : Finset Blk → Blk → 𝔽 → ℝ) (E0 : Blk → ℝ) (K : Finset Blk → 𝔽 → ℝ)
    (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  (∏ l ∈ Z, Real.exp (E0 l))⁻¹ *
    K₂ (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L (nb Z)) (fun a : Ω → ℝ => ∫ ω, a ω ∂P)
      (fun x => Real.exp (-Vt x φ)) (fun X ω => K X (ζ ω + φ)) (fun x ω => Pfun V Vt (ζ ω) x φ)
      (fun W l => Real.exp (Fn W l φ)) (fun W l => Real.exp (-Fn W l φ)) Z

/-! ### 抽取的代数（与 `EstOf` 相同，只对体的一步） -/

variable {i : ℕ} {A : Finset Blk}

lemma vLk (hodd : Odd L) (hA : ∀ l ∈ A, l.lev = i + 1) (Vt : Blk → ℝ) {l : Blk} (hl : l ∈ A) :
    vL (up (L := L)) (kids L A) (fun x => Real.exp (-Vt x)) l = Real.exp (-∑ x ∈ kids L {l}, Vt x) := by
  rw [vL, wt, ← sum_neg_distrib, Real.exp_sum]
  refine prod_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter, mem_kids hodd hA, Bulk.kids_one hodd (hA l hl)]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hl, h⟩⟩

lemma smA_sm (hL : 0 < L) (hA : ∀ l ∈ A, l.lev = i + 1) {W : Finset Blk} (hW : W ∈ SmA L A) {l : Blk}
    (hl : l ∈ W) : W ∈ sm L l := by
  obtain ⟨h1, h2, h3⟩ := mem_SmA.1 hW
  exact mem_filter.2 ⟨mem_SmA.2 ⟨small_nb hL (fun y hy => hA y (h1 hy)) h2 h3 hl (mem_singleton_self l),
    h2, h3⟩, hl⟩

lemma sm_filter (hL : 0 < L) (hA : ∀ l ∈ A, l.lev = i + 1) (l : Blk) :
    (sm L l).filter (fun W => W ∈ SmA L A) = (SmA L A).filter fun W => l ∈ W := by
  ext W
  simp only [mem_filter]
  exact ⟨fun h1 => ⟨h1.2, (mem_filter.1 h1.1).2⟩, fun h1 => ⟨smA_sm hL hA h1.1 h1.2, h1.1⟩⟩

lemma sel_sum (hL : 0 < L) (hA : ∀ l ∈ A, l.lev = i + 1) {W : Finset Blk} (hW : W ∈ SmA L A)
    (A' : Finset Blk) (σ : ℂ) (g : Finset Blk → Blk → ℂ) :
    ∑ l ∈ A', ∑ W' ∈ sm L l, (if W' = W then σ else 0) * g W' l = σ * ∑ l ∈ W ∩ A', g W l := by
  have h1 : ∀ l ∈ A', ∑ W' ∈ sm L l, (if W' = W then σ else 0) * g W' l =
      if l ∈ W then σ * g W l else 0 := by
    intro l _
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq']
    exact if_congr ⟨fun h2 => (mem_filter.1 h2).2, fun h2 => smA_sm hL hA hW h2⟩ rfl rfl
  rw [sum_congr rfl h1, ← sum_filter, mul_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext l; simp only [mem_filter, mem_inter]; tauto

lemma newWk (hodd : Odd L) (hA : ∀ l ∈ A, l.lev = i + 1) (Vt : Blk → ℝ) (Fn : Finset Blk → Blk → ℝ)
    {l : Blk} (hl : l ∈ A) :
    ((newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt x)) (fun W l => Real.exp (Fn W l))
      (SmA L A) l : ℝ) : ℂ) = Complex.exp (((-∑ x ∈ kids L {l}, Vt x : ℝ) : ℂ) + ∑ W ∈ sm L l,
        (if W ∈ SmA L A then 1 else 0) * ((Fn W l : ℝ) : ℂ)) := by
  have h1 : newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt x)) (fun W l => Real.exp (Fn W l))
      (SmA L A) l = Real.exp (-∑ x ∈ kids L {l}, Vt x +
        ∑ W ∈ (SmA L A).filter (fun W => l ∈ W), Fn W l) := by
    rw [newW, vLk hodd hA Vt hl, Real.exp_add, Real.exp_sum]
  rw [h1, ← sm_filter hodd.pos hA l, sum_filter]
  push_cast
  congr 2
  refine sum_congr rfl fun W _ => ?_
  split_ifs <;> simp

lemma cast_wt (Fn : Blk → ℝ) (A' : Finset Blk) :
    ((wt (fun l => Real.exp (Fn l)) A' : ℝ) : ℂ) = Complex.exp (∑ l ∈ A', ((Fn l : ℝ) : ℂ)) := by
  rw [wt, Complex.exp_sum]; push_cast; rfl

/-! ### 前提 -/

/-- 两组数据的单项的界。 -/
structure TwoHyp (F : Fld 𝔽 L) (n i : ℕ) (τ R cP CH : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : Bool → Ω → 𝔽) (V Vt : Bool → Blk → 𝔽 → ℝ) (Fn : Bool → Finset Blk → Blk → 𝔽 → ℝ)
    (K : Bool → Finset Blk → 𝔽 → ℝ) (k : Finset Blk → ℝ) (H : Blk → Ω → 𝔽 → ℝ) : Prop where
  ζm : ∀ b, Measurable (ζ b)
  Km : ∀ b X, Measurable (K b X)
  Vm : ∀ b x, Measurable (V b x)
  Vtn : ∀ b x, F.NiceN n {x} (Vt b x)
  Fnn : ∀ b W l, F.NiceN n {l} (Fn b W l)
  hk : ∀ X, 0 ≤ k X
  H0 : ∀ x ω φ, 0 ≤ H x ω φ
  Hc : ∀ (O : Finset Blk) ω, ConvexOn ℝ Set.univ fun φ => ∏ x ∈ O, H x ω φ
  HI : ∀ (O : Finset Blk), (∀ x ∈ O, x.lev = i) → ∀ φ, Integrable (fun ω => ∏ x ∈ O, H x ω φ) P ∧
    ∫ ω, ∏ x ∈ O, H x ω φ ∂P ≤ CH ^ O.card * ∏ l ∈ O.image (up (L := L)), F.G l φ
  hK : ∀ X, X.Nonempty → (∀ x ∈ X, x.lev = i) → ∀ ω, F.PS n τ X
    (fun r => K r.2 X (ζ r.2 ω + r.1)) fun φ => k X * ∏ x ∈ X, H x ω φ
  hP : ∀ x : Blk, x.lev = i → ∀ ω, F.PS n τ {x} (fun r => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1)
    fun φ => cP * H x ω φ
  hE : ∀ l : Blk, l.lev = i + 1 → ∀ Q ⊆ kids L {l}, F.PS n τ {l}
    (fun r => Real.exp (-∑ x ∈ Q, Vt r.2 x r.1)) fun _ => 2
  hF : ∀ l : Blk, l.lev = i + 1 → ∀ z : Finset Blk → ℂ, (∀ W ∈ sm L l, ‖z W‖ ≤ R) → ∀ φ f, F.p l f ≤ 1 →
    PJ n τ (fun s : ℝ => Complex.exp (((-∑ x ∈ kids L {l}, Vt false x (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, z W * ((Fn false W l (φ + s • f) : ℝ) : ℂ)))
      (fun s : ℝ => Complex.exp (((-∑ x ∈ kids L {l}, Vt true x (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, z W * ((Fn true W l (φ + s • f) : ℝ) : ℂ))) (4 * F.G l φ)

variable {F : Fld 𝔽 L} {n : ℕ} {τ R cP CH : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ζ : Bool → Ω → 𝔽} {V Vt : Bool → Blk → 𝔽 → ℝ}
  {Fn : Bool → Finset Blk → Blk → 𝔽 → ℝ} {K : Bool → Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ}
  {H : Blk → Ω → 𝔽 → ℝ}

namespace TwoHyp

/-- **成对的抽取因子。** -/
theorem alt_pair (h : TwoHyp F n i τ R cP CH P ζ V Vt Fn K k H) (hτ : 0 < τ) {R' : ℝ} (hR' : 1 < R')
    {A' : Finset Blk} (hA : ∀ l ∈ A', l.lev = i + 1) {α : Type*} [DecidableEq α] (𝒜 : Finset α)
    (b : ((_ : Blk) × Finset Blk) → ℂ) (e : α → ((_ : Blk) × Finset Blk) → ℂ)
    (hy : ∀ z : α → ℂ, (∀ a, ‖z a‖ ≤ R') → ∀ k ∈ Bulk.idx L A', ‖Jet.par 𝒜 b e z k‖ ≤ R) (φ f : 𝔽)
    (hf : ∀ l ∈ A', F.p l f ≤ 1) :
    PJ n τ (fun s : ℝ => Complex.exp (∑ l ∈ A', (((-∑ x ∈ kids L {l}, Vt false x (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, b ⟨l, W⟩ * ((Fn false W l (φ + s • f) : ℝ) : ℂ))) *
      ∏ a ∈ 𝒜, (Complex.exp (∑ l ∈ A', ∑ W ∈ sm L l,
        e a ⟨l, W⟩ * ((Fn false W l (φ + s • f) : ℝ) : ℂ)) - 1))
      (fun s : ℝ => Complex.exp (∑ l ∈ A', (((-∑ x ∈ kids L {l}, Vt true x (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, b ⟨l, W⟩ * ((Fn true W l (φ + s • f) : ℝ) : ℂ))) *
      ∏ a ∈ 𝒜, (Complex.exp (∑ l ∈ A', ∑ W ∈ sm L l,
        e a ⟨l, W⟩ * ((Fn true W l (φ + s • f) : ℝ) : ℂ)) - 1))
      ((n + 1) * (8 ^ A'.card * ∏ l ∈ A', F.G l φ) * (2 / R') ^ 𝒜.card) := by
  set s0 : Bool → ℝ → ℂ := fun c s =>
    ((-∑ l ∈ A', ∑ x ∈ kids L {l}, Vt c x (φ + s • f) : ℝ) : ℂ) with hs0
  set sk : Bool → ((_ : Blk) × Finset Blk) → ℝ → ℂ := fun c k s =>
    ((Fn c k.2 k.1 (φ + s • f) : ℝ) : ℂ) with hsk
  have c0 : ∀ c, ContDiff ℝ n (s0 c) := fun c => by
    have h1 : F.NiceN n (A'.biUnion fun l => kids L {l})
        fun φ => -∑ l ∈ A', ∑ x ∈ kids L {l}, Vt c x φ :=
      (NiceN.sum _ fun l hl => NiceN.sum _ fun x hx => (h.Vtn c x).mono
        (singleton_subset_iff.2 (mem_biUnion.2 ⟨l, hl, hx⟩))).neg
    exact h1.sm φ f
  have ck : ∀ c, ∀ k ∈ Bulk.idx L A', ContDiff ℝ n (sk c k) := fun c k _ => (h.Fnn c k.2 k.1).sm φ f
  have hlin : ∀ (c : Bool) (y : ((_ : Blk) × Finset Blk) → ℂ) (s : ℝ), lin (Bulk.idx L A') (s0 c) (sk c) y s =
      ∑ l ∈ A', (((-∑ x ∈ kids L {l}, Vt c x (φ + s • f) : ℝ) : ℂ) +
        ∑ W ∈ sm L l, y ⟨l, W⟩ * ((Fn c W l (φ + s • f) : ℝ) : ℂ)) := fun c y s => by
    rw [lin, Bulk.idx, sum_sigma, sum_add_distrib]
    congr 1
    simp only [hs0]
    push_cast
    rw [sum_neg_distrib]
  have hpair : ∀ y : ((_ : Blk) × Finset Blk) → ℂ, (∀ k ∈ Bulk.idx L A', ‖y k‖ ≤ R) →
      PJ n τ (fun r => Complex.exp (lin (Bulk.idx L A') (s0 false) (sk false) y r))
        (fun r => Complex.exp (lin (Bulk.idx L A') (s0 true) (sk true) y r))
        (8 ^ A'.card * ∏ l ∈ A', F.G l φ) := by
    intro y hy
    have h1 := PJ.prod hτ A' fun l hl => h.hF l (hA l hl) (fun W => y ⟨l, W⟩)
      (fun W hW => hy ⟨l, W⟩ (mem_sigma.2 ⟨hl, hW⟩)) φ f (hf l hl)
    simp only [← Complex.exp_sum, ← hlin] at h1
    refine h1.mono hτ (le_of_eq ?_)
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun l _ => by ring
  have h3 : ∀ (c : Bool) (a : α) (r : ℝ), ∑ k ∈ Bulk.idx L A', e a k * sk c k r =
      ∑ l ∈ A', ∑ W ∈ sm L l, e a ⟨l, W⟩ * ((Fn c W l (φ + r • f) : ℝ) : ℂ) := fun c a r => by
    rw [Bulk.idx, sum_sigma]
  have hB : ∀ c : Bool, ∀ y : ((_ : Blk) × Finset Blk) → ℂ, (∀ k ∈ Bulk.idx L A', ‖y k‖ ≤ R) →
      Jn n (fun r => Complex.exp (lin (Bulk.idx L A') (s0 c) (sk c) y r)) 0 ≤
        8 ^ A'.card * ∏ l ∈ A', F.G l φ := fun c y hy => by
    cases c
    · exact (hpair y hy).b0
    · exact (hpair y hy).b1
  have hsm : ∀ c : Bool, ContDiff ℝ n (fun r => Complex.exp (lin (Bulk.idx L A') (s0 c) (sk c) b r) *
      ∏ a ∈ 𝒜, (Complex.exp (∑ k ∈ Bulk.idx L A', e a k * sk c k r) - 1)) := fun c =>
    (lin_smooth (c0 c) (ck c) b).cexp.mul (contDiff_prod fun a _ =>
      ((ContDiff.sum fun k hk => contDiff_const.mul (ck c k hk)).cexp).sub contDiff_const)
  have h4 := fun c => Jn_alt_exp (t := 0) (c0 c) (ck c) 𝒜 b e hR' (hB c) hy
  have h5 := Jn_alt_exp_sub (t := 0) (c0 true) (ck true) (c0 false) (ck false) 𝒜 b e hR'
    (fun y hy => (hpair y hy).df) hy
  simp only [hlin, h3] at h4 h5 hsm
  refine ⟨hsm false, hsm true, h4 false, h4 true, h5.trans (le_of_eq ?_)⟩
  ring

/-- 抽取因子的大小。 -/
noncomputable def ρP (n : ℕ) (R : ℝ) : ℝ := 2 * (n + 1) * 8 ^ 8 * (2 / (R - 1))

lemma ρP_nonneg (n : ℕ) (hR : 2 < R) : 0 ≤ ρP n R := by
  have : 0 < R - 1 := by linarith
  unfold ρP; positivity

lemma pow_boundP (n : ℕ) (hR : 2 < R) {m c : ℕ} (hm : 1 ≤ m) (hc : c ≤ 8 * m) :
    2 * ((n + 1) * 8 ^ c * (2 / (R - 1)) ^ m) ≤ ρP n R ^ m := by
  have h0 : 0 ≤ 2 / (R - 1) := by have : 0 < R - 1 := by linarith
                                  positivity
  have h1 : (1 : ℝ) ≤ 2 * (n + 1) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                        linarith
  have h2 : 2 * ((n : ℝ) + 1) ≤ (2 * (n + 1)) ^ m := le_self_pow₀ h1 (by omega)
  have h3 : (8 : ℝ) ^ c ≤ (8 ^ 8) ^ m := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hc
  rw [ρP, mul_pow, mul_pow]
  calc 2 * ((n + 1) * 8 ^ c * (2 / (R - 1)) ^ m) = 2 * ((n : ℝ) + 1) * 8 ^ c * (2 / (R - 1)) ^ m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by positivity))
        (pow_nonneg h0 m)

variable {A : Finset Blk}

lemma nice_vL (h : TwoHyp F n i τ R cP CH P ζ V Vt Fn K k H) (hodd : Odd L)
    (hA : ∀ l ∈ A, l.lev = i + 1) (c : Bool) {l : Blk} (hl : l ∈ A) :
    F.NiceN n {l} fun φ => vL (up (L := L)) (kids L A) (fun x => Real.exp (-Vt c x φ)) l := by
  simp only [vLk hodd hA (fun x => Vt c x _) hl]
  refine (NiceN.sum (X := {l}) _ fun x hx => (h.Vtn c x).up fun y hy => ?_).neg.exp
  rw [mem_singleton.1 hy, mem_singleton]
  exact (Bulk.kids_one hodd (hA l hl)).1 hx

set_option maxHeartbeats 1000000 in
theorem extrPos (h : TwoHyp F n i τ R cP CH P ζ V Vt Fn K k H) (hτ : 0 < τ) (hodd : Odd L)
    (hA : ∀ l ∈ A, l.lev = i + 1) (hR : 2 < R) {𝒲 : Finset (Finset Blk)} (h𝒲 : 𝒲 ⊆ SmA L A)
    (hne : 𝒲.Nonempty) :
    PairBd (F.BdN n) τ (U 𝒲) (fun r : 𝔽 × Bool =>
      wt (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt r.2 x r.1)) (U 𝒲) *
        ∏ W ∈ 𝒲, (wt (fun l => Real.exp (Fn r.2 W l r.1)) W - 1)) (ρP n R ^ 𝒲.card) := by
  have hU := Bulk.sm_U h𝒲
  have hU' : ∀ l ∈ U 𝒲, l.lev = i + 1 := fun l hl => hA l (hU hl)
  have hni : ∀ c, F.NiceN n (U 𝒲) fun φ =>
      wt (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt c x φ)) (U 𝒲) *
        ∏ W ∈ 𝒲, (wt (fun l => Real.exp (Fn c W l φ)) W - 1) := fun c =>
    NiceN.mul (NiceN.prod _ fun l hl => (h.nice_vL hodd hA c (hU hl)).mono (singleton_subset_iff.2 hl))
      (NiceN.prod _ fun W hW => NiceN.sub (NiceN.prod _ fun l hl =>
        (h.Fnn c W l).exp.mono (singleton_subset_iff.2 (mem_U.2 ⟨W, hW, hl⟩))) (NiceN.const n _ 1))
  have h2 : F.PS n τ (U 𝒲) (fun r : 𝔽 × Bool =>
      wt (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt r.2 x r.1)) (U 𝒲) *
        ∏ W ∈ 𝒲, (wt (fun l => Real.exp (Fn r.2 W l r.1)) W - 1))
      (fun φ => (n + 1) * 8 ^ (U 𝒲).card * (2 / (R - 1)) ^ 𝒲.card * ∏ l ∈ U 𝒲, F.G l φ) := by
    refine PS.of_line (hni false) (hni true) fun φ f hf => ?_
    have h1 := h.alt_pair hτ (R' := R - 1) (by linarith) hU' 𝒲
      (fun _ => 0) (fun W k => if k.2 = W then 1 else 0) (fun z hz k _ => ?_) φ f hf
    · have e0 : ∀ c, ln (fun φ => wt (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt c x φ)) (U 𝒲) *
          ∏ W ∈ 𝒲, (wt (fun l => Real.exp (Fn c W l φ)) W - 1)) φ f =
          fun s : ℝ => Complex.exp (∑ l ∈ U 𝒲, (((-∑ x ∈ kids L {l}, Vt c x (φ + s • f) : ℝ) : ℂ) +
            ∑ W ∈ sm L l, (0 : ℂ) * ((Fn c W l (φ + s • f) : ℝ) : ℂ))) *
          ∏ W ∈ 𝒲, (Complex.exp (∑ l ∈ U 𝒲, ∑ W' ∈ sm L l,
            (if W' = W then 1 else 0) * ((Fn c W' l (φ + s • f) : ℝ) : ℂ)) - 1) := fun c => by
        funext s
        simp only [ln]
        push_cast
        congr 1
        · rw [wt, Complex.exp_sum]
          push_cast
          refine prod_congr rfl fun l hl => ?_
          rw [vLk hodd hA (fun x => Vt c x (φ + s • f)) (hU hl)]
          simp
        · refine prod_congr rfl fun W hW => ?_
          rw [cast_wt, sel_sum hodd.pos hA (h𝒲 hW) (U 𝒲) 1 fun W l => ((Fn c W l (φ + s • f) : ℝ) : ℂ),
            one_mul, inter_eq_left.2 fun l hl => mem_U.2 ⟨W, hW, hl⟩]
      rw [e0, e0]
      exact h1.mono hτ (le_of_eq (by ring))
    · have := Bulk.par_one 𝒲 (R' := R - 1) (by linarith) (fun _ => 0) (fun _ => by simp)
        (fun W k => if k.2 = W then 1 else 0) (fun W k => by split_ifs <;> simp)
        (fun k a _ a' _ h1 h2 => by
          simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
          rw [← h1, ← h2]) z hz k
      linarith
  have h0 : 0 ≤ 2 / (R - 1) := by have : 0 < R - 1 := by linarith
                                  positivity
  exact (pairNormSys (normSysN F n) hτ.le).mono (h2.pairBd hτ (by positivity))
    (pow_boundP n hR (card_pos.2 hne) (Bulk.card_U_le h𝒲))

set_option maxHeartbeats 1000000 in
theorem extrNeg (h : TwoHyp F n i τ R cP CH P ζ V Vt Fn K k H) (hτ : 0 < τ) (hodd : Odd L)
    (hA : ∀ l ∈ A, l.lev = i + 1) (hR : 2 < R) {𝒲 : Finset (Finset Blk)} (h𝒲 : 𝒲 ⊆ SmA L A)
    (hne : 𝒲.Nonempty) {A' : Finset Blk} (hA' : A' ⊆ U 𝒲) :
    PairBd (F.BdN n) τ A' (fun r : 𝔽 × Bool =>
      wt (newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt r.2 x r.1))
        (fun W l => Real.exp (Fn r.2 W l r.1)) (SmA L A)) A' *
        ∏ W ∈ 𝒲, (wt (fun l => Real.exp (-Fn r.2 W l r.1)) (W ∩ A') - 1)) (ρP n R ^ 𝒲.card) := by
  have hU := hA'.trans (Bulk.sm_U h𝒲)
  have hU' : ∀ l ∈ A', l.lev = i + 1 := fun l hl => hA l (hU hl)
  have hni : ∀ c, F.NiceN n A' fun φ =>
      wt (newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt c x φ))
        (fun W l => Real.exp (Fn c W l φ)) (SmA L A)) A' *
        ∏ W ∈ 𝒲, (wt (fun l => Real.exp (-Fn c W l φ)) (W ∩ A') - 1) := fun c =>
    NiceN.mul (NiceN.prod _ fun l hl => ((h.nice_vL hodd hA c (hU hl)).mul (NiceN.prod _ fun W _ =>
        (h.Fnn c W l).exp)).mono (singleton_subset_iff.2 hl))
      (NiceN.prod _ fun W hW => NiceN.sub (NiceN.prod _ fun l hl =>
        (h.Fnn c W l).neg.exp.mono (singleton_subset_iff.2 (mem_inter.1 hl).2)) (NiceN.const n _ 1))
  have h2 : F.PS n τ A' (fun r : 𝔽 × Bool =>
      wt (newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt r.2 x r.1))
        (fun W l => Real.exp (Fn r.2 W l r.1)) (SmA L A)) A' *
        ∏ W ∈ 𝒲, (wt (fun l => Real.exp (-Fn r.2 W l r.1)) (W ∩ A') - 1))
      (fun φ => (n + 1) * 8 ^ A'.card * (2 / (R - 1)) ^ 𝒲.card * ∏ l ∈ A', F.G l φ) := by
    refine PS.of_line (hni false) (hni true) fun φ f hf => ?_
    have h1 := h.alt_pair hτ (R' := R - 1) (by linarith) hU' 𝒲
      (fun k => if k.2 ∈ SmA L A then 1 else 0) (fun W k => if k.2 = W then -1 else 0)
      (fun z hz k _ => ?_) φ f hf
    · have e0 : ∀ c, ln (fun φ => wt (newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt c x φ))
          (fun W l => Real.exp (Fn c W l φ)) (SmA L A)) A' *
          ∏ W ∈ 𝒲, (wt (fun l => Real.exp (-Fn c W l φ)) (W ∩ A') - 1)) φ f =
          fun s : ℝ => Complex.exp (∑ l ∈ A', (((-∑ x ∈ kids L {l}, Vt c x (φ + s • f) : ℝ) : ℂ) +
            ∑ W ∈ sm L l, (if W ∈ SmA L A then 1 else 0) * ((Fn c W l (φ + s • f) : ℝ) : ℂ))) *
          ∏ W ∈ 𝒲, (Complex.exp (∑ l ∈ A', ∑ W' ∈ sm L l,
            (if W' = W then -1 else 0) * ((Fn c W' l (φ + s • f) : ℝ) : ℂ)) - 1) := fun c => by
        funext s
        simp only [ln]
        push_cast
        congr 1
        · rw [wt, Complex.exp_sum]
          push_cast
          refine prod_congr rfl fun l hl => ?_
          have := newWk hodd hA (fun x => Vt c x (φ + s • f)) (fun W l => Fn c W l (φ + s • f)) (hU hl)
          rw [this]; push_cast; rfl
        · refine prod_congr rfl fun W hW => ?_
          rw [cast_wt, sel_sum hodd.pos hA (h𝒲 hW) A' (-1) fun W l => ((Fn c W l (φ + s • f) : ℝ) : ℂ)]
          push_cast
          rw [sum_neg_distrib, neg_one_mul]
      rw [e0, e0]
      exact h1.mono hτ (le_of_eq (by ring))
    · have := Bulk.par_one 𝒲 (R' := R - 1) (by linarith)
        (fun k => if k.2 ∈ SmA L A then 1 else 0) (fun _ => by split_ifs <;> simp)
        (fun W k => if k.2 = W then -1 else 0) (fun W k => by split_ifs <;> simp)
        (fun k a _ a' _ h1 h2 => by
          simp only [ne_eq, ite_eq_right_iff, neg_eq_zero, one_ne_zero, imp_false, not_not] at h1 h2
          rw [← h1, ← h2]) z hz k
      linarith
  have h0 : 0 ≤ 2 / (R - 1) := by have : 0 < R - 1 := by linarith
                                  positivity
  exact (pairNormSys (normSysN F n) hτ.le).mono (h2.pairBd hτ (by positivity))
    (pow_boundP n hR (card_pos.2 hne) ((card_le_card hA').trans (Bulk.card_U_le h𝒲)))

set_option maxHeartbeats 2000000 in
/-- **成对的涨落积分。** -/
theorem fluct_pair (h : TwoHyp F n i τ R cP CH P ζ V Vt Fn K k H) (hτ : 0 < τ) (hodd : Odd L)
    (hA : ∀ l ∈ A, l.lev = i + 1) (hcP : 0 ≤ cP) (hCH : 1 ≤ CH) {𝒞 : Finset (Finset Blk ⊕ Blk)}
    (h𝒞 : 𝒞 ⊆ (polys (kids L A)).disjSum (kids L A)) (hV : V₁ (Tch L) (kids L A) 𝒞) (hne : 𝒞.Nonempty) :
    PairBd (F.BdN n) τ (supp (cl (up (L := L))) 𝒞) (fun r : 𝔽 × Bool =>
      wgt (up (L := L)) (Tch L) (kids L A) (fun a : Ω → ℝ => ∫ ω, a ω ∂P) (fun x => Real.exp (-Vt r.2 x r.1))
        (fun X ω => K r.2 X (ζ r.2 ω + r.1)) (fun x ω => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1) 𝒞)
      (∏ a ∈ 𝒞, w1 ∅ (kids L A) (64 * CH) cP k a) := by
  obtain ⟨g1, g2, g3, g4⟩ := Bulk.geo𝒞 h𝒞 (tch_refl hodd.pos) hV
  set 𝒴 := 𝒞.toLeft with h𝒴
  set 𝒟 := 𝒞.toRight with h𝒟
  set Z := supp (cl (up (L := L))) 𝒞 with hZ
  set O := U 𝒴 ∪ 𝒟 with hO
  have hOeq : occ 𝒞 = O := rfl
  have hOk : O ⊆ kids L A := by
    refine union_subset (fun x hx => ?_) g3
    obtain ⟨X, hX, hxX⟩ := mem_U.1 hx
    exact (mem_polys.1 (g1 hX)).1 hxX
  have hklev : ∀ x ∈ kids L A, x.lev = i := fun x hx => by
    have := hA _ ((mem_kids hodd hA).1 hx); simpa [up] using this
  have hOlev : ∀ x ∈ O, x.lev = i := fun x hx => hklev x (hOk hx)
  have hOZ : ∀ x ∈ O, up (L := L) x ∈ Z := fun x hx => mem_supp_cl (q := up (L := L)) (hOeq ▸ hx)
  have hZO : Z ⊆ O.image (up (L := L)) := by
    intro l hl
    obtain ⟨a, ha, hla⟩ := mem_biUnion.1 hl
    rcases a with X | x
    · simp only [cl, Sum.elim_inl] at hla
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hla
      exact mem_image_of_mem _ (mem_union_left _ (mem_U.2 ⟨X, mem_toLeft.2 ha, hx⟩))
    · simp only [cl, Sum.elim_inr, mem_singleton] at hla
      rw [hla]; exact mem_image_of_mem _ (mem_union_right _ (mem_toRight.2 ha))
  have hZA : Z ⊆ A := fun l hl => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hZO hl)
    exact (mem_kids hodd hA).1 (hOk hx)
  -- 逐点的界
  set c0 : ℝ := 2 * (2 ^ 𝒴.card * ∏ X ∈ 𝒴, k X) * (2 ^ 𝒟.card * cP ^ 𝒟.card) with hc0
  have hkp : 0 ≤ ∏ X ∈ 𝒴, k X := prod_nonneg fun X _ => h.hk X
  have hc00 : 0 ≤ c0 := by positivity
  set a : Ω → 𝔽 × Bool → ℝ := fun ω r => (∏ X ∈ 𝒴, K r.2 X (ζ r.2 ω + r.1)) *
    ∏ x ∈ 𝒟, Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1 with ha
  have hω : ∀ ω, F.PS n τ O (a ω) fun φ => c0 * ∏ x ∈ O, H x ω φ := by
    intro ω
    have h1 := PS.prod hτ 𝒴 (S := fun X => X) fun X hX =>
      h.hK X (mem_polys.1 (g1 hX)).2 (fun x hx => hklev x ((mem_polys.1 (g1 hX)).1 hx)) ω
    have h2 := PS.prod hτ 𝒟 (S := fun x => {x}) fun x hx => h.hP x (hklev x (g3 hx)) ω
    refine ((h1.mul hτ h2).mono_set ?_).mono hτ fun φ => le_of_eq ?_
    · refine union_subset (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨X, hX, hxX⟩ := mem_biUnion.1 hx
        exact mem_union_left _ (mem_U.2 ⟨X, hX, hxX⟩)
      · obtain ⟨y, hy, hxy⟩ := mem_biUnion.1 hx
        rw [mem_singleton.1 hxy]; exact mem_union_right _ hy
    · have h3 : ∏ x ∈ U 𝒴, H x ω φ = ∏ X ∈ 𝒴, ∏ x ∈ X, H x ω φ := prod_biUnion g2
      rw [hO, prod_union g4.symm, h3, hc0]
      simp only [prod_mul_distrib, prod_const]
      ring
  have hm : ∀ b, Measurable fun r : 𝔽 × Ω => a r.2 (r.1, b) := fun b => by
    have h1 : Measurable fun r : 𝔽 × Ω => ζ b r.2 + r.1 := ((h.ζm b).comp measurable_snd).add measurable_fst
    refine (Finset.measurable_prod _ fun X _ => (h.Km b X).comp h1).mul
      (Finset.measurable_prod _ fun x _ => ?_)
    exact (((h.Vm b x).comp h1).neg.exp).sub (((h.Vtn b x).meas.comp measurable_fst).neg.exp)
  have hint := PS.integral hω hm (fun φ => (h.HI O hOlev φ).1.const_mul c0) (fun ω => by
    simpa only [smul_eq_mul] using (h.Hc O ω).smul hc00) hτ
  have hint2 : F.PS n τ Z (fun r => ∫ ω, a ω r ∂P) fun φ => c0 * CH ^ O.card * ∏ l ∈ Z, F.G l φ := by
    refine (hint.up hOZ).mono hτ fun φ => ?_
    rw [integral_const_mul]
    have h9 : CH ^ O.card * ∏ l ∈ O.image (up (L := L)), F.G l φ ≤ CH ^ O.card * ∏ l ∈ Z, F.G l φ := by
      refine mul_le_mul_of_nonneg_left (F.prod_G_mono (fun l hl => ?_) φ) (by positivity)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      exact hOZ x hx
    exact (mul_le_mul_of_nonneg_left ((h.HI O hOlev φ).2.trans h9) hc00).trans
      (le_of_eq (mul_assoc c0 _ _).symm)
  -- 未占据的块
  set Q := units (up (L := L)) (kids L A) Z \ occ 𝒞 with hQ
  have hQZ : ∀ x ∈ Q, up (L := L) x ∈ Z := fun x hx => by
    have h9 := (mem_sdiff.1 hx).1
    rw [units, mem_filter] at h9; exact h9.2
  have hE2 : F.PS n τ Z (fun r : 𝔽 × Bool => ∏ l ∈ Z,
      Real.exp (-∑ x ∈ Q.filter (fun x => up (L := L) x = l), Vt r.2 x r.1)) fun _ => 4 ^ Z.card := by
    have h1 := PS.prod hτ Z (S := fun l => {l}) (F := F) (n := n)
      (c := fun l r => Real.exp (-∑ x ∈ Q.filter (fun x => up (L := L) x = l), Vt r.2 x r.1))
      (W := fun _ _ => 2) fun l hl => h.hE l (hA l (hZA hl)) _ fun x hx =>
        (Bulk.kids_one hodd (hA l (hZA hl))).2 (mem_filter.1 hx).2
    refine (h1.mono_set fun x hx => ?_).mono hτ fun φ => ?_
    · obtain ⟨y, hy, hxy⟩ := mem_biUnion.1 hx
      rw [mem_singleton.1 hxy]; exact hy
    · rw [prod_const]; norm_num
  have hfun : (fun r : 𝔽 × Bool =>
      wgt (up (L := L)) (Tch L) (kids L A) (fun a : Ω → ℝ => ∫ ω, a ω ∂P) (fun x => Real.exp (-Vt r.2 x r.1))
        (fun X ω => K r.2 X (ζ r.2 ω + r.1)) (fun x ω => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1) 𝒞) =
      fun r => (∫ ω, a ω r ∂P) * ∏ l ∈ Z,
        Real.exp (-∑ x ∈ Q.filter (fun x => up (L := L) x = l), Vt r.2 x r.1) := by
    funext r
    rw [wgt, if_pos hV.1]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, Finset.prod_apply, ha]; rfl
    · rw [wt, ← prod_fiberwise_of_maps_to hQZ]
      refine prod_congr rfl fun l _ => ?_
      rw [← sum_neg_distrib, Real.exp_sum]
  rw [hfun]
  have hfin := (hint2.mul hτ hE2).mono_set (Y := Z) (union_self Z).subset
  have hOc : O.card = ∑ X ∈ 𝒴, X.card + 𝒟.card := by
    rw [hO, card_union_of_disjoint g4.symm]
    congr 1
    exact card_biUnion g2
  have hYc : 𝒴.card ≤ ∑ X ∈ 𝒴, X.card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun X hX => (mem_polys.1 (g1 hX)).2.card_pos
  have hO1 : 1 ≤ O.card := by
    obtain ⟨a, ha⟩ := hne
    refine card_pos.2 ?_
    rcases a with X | x
    · obtain ⟨x, hx⟩ := (mem_polys.1 (g1 (mem_toLeft.2 ha))).2
      exact ⟨x, mem_union_left _ (mem_U.2 ⟨X, mem_toLeft.2 ha, hx⟩)⟩
    · exact ⟨x, mem_union_right _ (mem_toRight.2 ha)⟩
  have hZc : Z.card ≤ O.card := (card_le_card hZO).trans card_image_le
  have h5 := (hfin.mono (W' := fun φ => (2 * (c0 * CH ^ O.card) * 4 ^ Z.card) * ∏ l ∈ Z, F.G l φ) hτ
    fun φ => le_of_eq (by ring)).pairBd hτ (by positivity)
  refine (pairNormSys (normSysN F n) hτ.le).mono h5 ?_
  have hw : ∏ a ∈ 𝒞, w1 ∅ (kids L A) (64 * CH) cP k a =
      (64 * CH) ^ O.card * ((∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card) := by
    rw [w1, prod_sum_elim]
    have h2 : ∏ x ∈ 𝒟, (if x ∈ kids L A then 64 * CH * cP else 0) = (64 * CH * cP) ^ 𝒟.card := by
      rw [← prod_const]; exact prod_congr rfl fun x hx => if_pos (g3 hx)
    rw [← h𝒴, ← h𝒟, h2, prod_mul_distrib, prod_pow_eq_pow_sum, mul_pow, hOc, pow_add]
    simp only [Finset.sdiff_empty]
    ring
  rw [hw, hc0]
  have h6 : (8 : ℝ) * (2 ^ 𝒴.card * 2 ^ 𝒟.card) * 4 ^ Z.card ≤ 64 ^ O.card := by
    have e1 : (2 : ℝ) ^ 𝒴.card * 2 ^ 𝒟.card ≤ 2 ^ O.card := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (4 : ℝ) ^ Z.card ≤ 4 ^ O.card := pow_le_pow_right₀ (by norm_num) hZc
    have e3 : (8 : ℝ) ≤ 8 ^ O.card := le_self_pow₀ (by norm_num) (by omega)
    calc (8 : ℝ) * (2 ^ 𝒴.card * 2 ^ 𝒟.card) * 4 ^ Z.card ≤ 8 ^ O.card * 2 ^ O.card * 4 ^ O.card :=
          mul_le_mul (mul_le_mul e3 e1 (by positivity) (by positivity)) e2 (by positivity) (by positivity)
      _ = 64 ^ O.card := by rw [← mul_pow, ← mul_pow]; norm_num
  have h7 : 0 ≤ CH ^ O.card * ((∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card) := by positivity
  calc _ = (8 : ℝ) * (2 ^ 𝒴.card * 2 ^ 𝒟.card) * 4 ^ Z.card *
        (CH ^ O.card * ((∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card)) := by ring
    _ ≤ 64 ^ O.card * (CH ^ O.card * ((∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card)) :=
        mul_le_mul_of_nonneg_right h6 h7
    _ = _ := by rw [mul_pow]; ring

end TwoHyp

end

end Flow

end ConformalPhi4
