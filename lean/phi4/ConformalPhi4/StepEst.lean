/-
一步中涨落积分的估计（`Step.Est.fluct`），由附录 B 的 B1（调节子）、B3（稳定性）、B4（`P` 的界）推出。

`SD` 是一步的几何：`Um` 是要积分并合并的第 `i` 层的块，其余的块上涨落场为零。体的一步与可变尺度的一步
都是它的特例。`Pot` 是势函数与抽取函数，`Pot.Est` 是附录 B 的单块估计。
-/
import ConformalPhi4.Noise
import ConformalPhi4.AltExp

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {i : ℕ}

/-- 一步的几何。`S` 是参与积分的胞腔。 -/
structure SD (N : Noise F i) (Λ Fz Um : Finset Blk) (q : Blk → Blk) (S : Finset N.C) (D : ℕ) :
    Prop where
  um_sub : Um ⊆ Λ
  fz_u : Disjoint Fz Um
  um_lev : ∀ x ∈ Um, x.lev = i
  q_um : ∀ x ∈ Um, q x = up (L := L) x
  q_off : ∀ x ∈ Λ, x ∉ Um → q x = x
  sep : ∀ x ∈ Λ, x ∉ Um → x ∉ Um.image q
  off : ∀ x ∈ Λ, x ∉ Um → ∀ c ∈ S, ∀ ω, F.p x (N.ζ c ω) = 0
  full : ∀ l ∈ Um.image q, ∀ x : Blk, x.lev = i → up (L := L) x = l → x ∈ Um
  fib : ∀ n ∈ Um.image q, (Um.filter fun x => q x = n).card ≤ D

variable {N : Noise F i} {Λ Fz Um : Finset Blk} {q : Blk → Blk} {S : Finset N.C} {D : ℕ}

lemma SD.p_le (h : SD N Λ Fz Um q S D) {x : Blk} (hx : x ∈ Λ) (f : 𝔽) : F.p x f ≤ F.p (q x) f := by
  by_cases hU : x ∈ Um
  · rw [h.q_um x hU]; exact F.p_up x f
  · rw [h.q_off x hx hU]

/-- 单块的 `P`。 -/
noncomputable def Pfun (V Vt : Blk → 𝔽 → ℝ) (ζ : 𝔽) (x : Blk) (φ : 𝔽) : ℝ :=
  Real.exp (-V x (ζ + φ)) - Real.exp (-Vt x φ)

/-- 涨落积分的一项。 -/
noncomputable def gg (K : Finset Blk → 𝔽 → ℝ) (V Vt : Blk → 𝔽 → ℝ) (𝒴 : Finset (Finset Blk))
    (𝒟 : Finset Blk) (ζ φ : 𝔽) : ℝ :=
  (∏ X ∈ 𝒴, K X (ζ + φ)) * ∏ x ∈ 𝒟, Pfun V Vt ζ x φ

variable {K : Finset Blk → 𝔽 → ℝ} {V Vt : Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ} {cP : ℝ}

lemma nice_shift {X : Finset Blk} {a : 𝔽 → ℝ} (ha : F.Nice X a) (ζ : 𝔽) :
    F.Nice X fun φ => a (ζ + φ) :=
  ⟨fun φ ψ h => ha.loc _ _ fun x hx => by rw [add_sub_add_left_eq_sub]; exact h x hx,
    ha.meas.comp (measurable_const_add ζ), fun φ T => by
      simpa only [add_assoc] using ha.sm (ζ + φ) T⟩

lemma nice_P (hV : ∀ x, F.Nice {x} (V x)) (hVt : ∀ x, F.Nice {x} (Vt x)) (ζ : 𝔽) (x : Blk) :
    F.Nice {x} (Pfun V Vt ζ x) := (nice_shift (hV x) ζ).neg.exp.sub (hVt x).neg.exp

/-- 联合可测性。 -/
lemma gg_meas {𝒴 : Finset (Finset Blk)} {𝒟 : Finset Blk} (hK : ∀ X ∈ 𝒴, Measurable (K X))
    (hV : ∀ x, Measurable (V x)) (hVt : ∀ x, Measurable (Vt x)) :
    Measurable fun r : 𝔽 × N.Ω => gg K V Vt 𝒴 𝒟 (N.fs S r.2) r.1 := by
  have h1 : Measurable fun r : 𝔽 × N.Ω => N.fs S r.2 + r.1 :=
    ((N.fs_meas S).comp measurable_snd).add measurable_fst
  have h2 : Measurable fun r : 𝔽 × N.Ω => ∏ X ∈ 𝒴, K X (N.fs S r.2 + r.1) :=
    Finset.measurable_prod _ fun X hX => (hK X hX).comp h1
  have h3 : Measurable fun r : 𝔽 × N.Ω => ∏ x ∈ 𝒟, Pfun V Vt (N.fs S r.2) x r.1 := by
    refine Finset.measurable_prod _ fun x _ => ?_
    have h4 : Measurable fun r : 𝔽 × N.Ω => V x (N.fs S r.2 + r.1) := (hV x).comp h1
    have h5 : Measurable fun r : 𝔽 × N.Ω => Vt x r.1 := (hVt x).comp measurable_fst
    exact h4.neg.exp.sub h5.neg.exp
  exact h2.mul h3

set_option maxHeartbeats 1000000 in
/-- 涨落积分的一项：可积性与范数的界。 -/
theorem core (h : SD N Λ Fz Um q S D) (hB1 : N.RegBound fun X φ =>
      2 ^ X.card * ∏ l ∈ X.image (up (L := L)), F.G l φ)
    (hK : ∀ X ∈ polys Λ, F.Bd X (K X) (k X)) (hk : ∀ X, 0 ≤ k X)
    (hV : ∀ x, F.Nice {x} (V x)) (hVt : ∀ x, F.Nice {x} (Vt x)) (hcP : 0 ≤ cP)
    (hP : ∀ x ∈ Um, ∀ ζ φ f, F.p x f ≤ 1 →
      J (fun s : ℝ => ((Pfun V Vt ζ x (φ + s • f) : ℝ) : ℂ)) 0 ≤ cP * F.Gh x ζ φ)
    {𝒴 : Finset (Finset Blk)} {𝒟 : Finset Blk} (h𝒴 : 𝒴 ⊆ polys Λ)
    (hdis : (𝒴 : Set (Finset Blk)).PairwiseDisjoint id) (h𝒟 : 𝒟 ⊆ Um) (h𝒟𝒴 : Disjoint 𝒟 (U 𝒴))
    {Z : Finset Blk} (hZ : ∀ x ∈ U 𝒴 ∪ 𝒟, q x ∈ Z) :
    (∀ φ, Integrable (fun ω => gg K V Vt 𝒴 𝒟 (N.fs S ω) φ) N.P) ∧
      F.Bd Z (fun φ => ∫ ω, gg K V Vt 𝒴 𝒟 (N.fs S ω) φ ∂N.P)
        ((∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card * 2 ^ ((U 𝒴 ∪ 𝒟) ∩ Um).card) := by
  set O := U 𝒴 ∪ 𝒟 with hO
  set O1 := O ∩ Um with hO1
  set O2 := O \ Um with hO2
  have hOΛ : O ⊆ Λ := by
    refine union_subset (fun x hx => ?_) (h𝒟.trans h.um_sub)
    obtain ⟨X, hX, hxX⟩ := mem_U.1 hx
    exact (mem_polys.1 (h𝒴 hX)).1 hxX
  set A0 := (∏ X ∈ 𝒴, k X) * cP ^ 𝒟.card with hA0
  have hA00 : 0 ≤ A0 := mul_nonneg (prod_nonneg fun X _ => hk X) (pow_nonneg hcP _)
  -- 逐点的界
  have hG2 : ∀ x ∈ O2, ∀ ω φ, F.G x (N.fs S ω + φ) = F.G x φ := by
    intro x hx ω φ
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
    refine G_loc (F := F) ?_
    rw [add_sub_cancel_right]
    exact N.p_fs fun c hc => h.off x (hOΛ h1) h2 c hc ω
  have hniceg : ∀ ω, F.Nice O fun φ => gg K V Vt 𝒴 𝒟 (N.fs S ω) φ := by
    intro ω
    refine Nice.mul (Nice.prod _ fun X hX => ?_) (Nice.prod _ fun x hx => ?_)
    · exact (nice_shift (hK X (h𝒴 hX)).1 _).mono fun x hx =>
        mem_union_left _ (mem_U.2 ⟨X, hX, hx⟩)
    · exact (nice_P hV hVt _ x).mono (singleton_subset_iff.2 (mem_union_right _ hx))
  have hsmall : ∀ f, (∀ l ∈ Z, F.p l f ≤ 1) → ∀ x ∈ O, F.p x f ≤ 1 := fun f hf x hx =>
    (h.p_le (hOΛ hx) f).trans (hf _ (hZ x hx))
  have hJ : ∀ ω φ f, (∀ x ∈ O, F.p x f ≤ 1) → ∀ t,
      J (fun s : ℝ => ((gg K V Vt 𝒴 𝒟 (N.fs S ω) (φ + s • f) : ℝ) : ℂ)) t ≤
        A0 * (∏ x ∈ O2, F.G x (φ + t • f)) * Real.exp (F.E O1 (N.fs S ω) (φ + t • f)) := by
    intro ω φ f hf t
    rw [J_line]
    set ψ := φ + t • f with hψ
    simp only [gg, Complex.ofReal_mul, Complex.ofReal_prod]
    have d1 : ∀ X ∈ 𝒴, D2at (fun s : ℝ => ((K X (N.fs S ω + (ψ + s • f)) : ℝ) : ℂ)) 0 :=
      fun X hX => (nice_shift (hK X (h𝒴 hX)).1 _).d2 ψ f 0
    have d2 : ∀ x ∈ 𝒟, D2at (fun s : ℝ => ((Pfun V Vt (N.fs S ω) x (ψ + s • f) : ℝ) : ℂ)) 0 :=
      fun x _ => (nice_P hV hVt _ x).d2 ψ f 0
    have b1 : ∀ X ∈ 𝒴, J (fun s : ℝ => ((K X (N.fs S ω + (ψ + s • f)) : ℝ) : ℂ)) 0 ≤
        k X * ∏ x ∈ X, F.G x (N.fs S ω + ψ) := fun X hX => by
      have h1 := (hK X (h𝒴 hX)).2 (N.fs S ω + ψ) f fun x hx =>
        hf x (mem_union_left _ (mem_U.2 ⟨X, hX, hx⟩))
      simpa only [add_assoc] using h1
    have b2 : ∀ x ∈ 𝒟, J (fun s : ℝ => ((Pfun V Vt (N.fs S ω) x (ψ + s • f) : ℝ) : ℂ)) 0 ≤
        cP * F.Gh x (N.fs S ω) ψ := fun x hx =>
      hP x (h𝒟 hx) _ _ f (hf x (mem_union_right _ hx))
    calc _ ≤ _ := J_mul_le (D2at.prod _ d1) (D2at.prod _ d2)
      _ ≤ (∏ X ∈ 𝒴, (k X * ∏ x ∈ X, F.G x (N.fs S ω + ψ))) *
          ∏ x ∈ 𝒟, (cP * F.Gh x (N.fs S ω) ψ) :=
          mul_le_mul ((J_prod_le _ d1).trans (prod_le_prod (fun _ _ => J_nonneg _ _) b1))
            ((J_prod_le _ d2).trans (prod_le_prod (fun _ _ => J_nonneg _ _) b2)) (J_nonneg _ _)
            (prod_nonneg fun X _ => mul_nonneg (hk X) (F.prod_G_nonneg _ _))
      _ = A0 * ((∏ x ∈ U 𝒴, F.G x (N.fs S ω + ψ)) * ∏ x ∈ 𝒟, F.Gh x (N.fs S ω) ψ) := by
          have h1 : ∏ x ∈ U 𝒴, F.G x (N.fs S ω + ψ) = ∏ X ∈ 𝒴, ∏ x ∈ X, F.G x (N.fs S ω + ψ) :=
            prod_biUnion hdis
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, h1, hA0]; ring
      _ ≤ A0 * ((∏ x ∈ O2, F.G x ψ) * ∏ x ∈ O1, F.Gh x (N.fs S ω) ψ) := by
          refine mul_le_mul_of_nonneg_left ?_ hA00
          set w : Blk → ℝ := fun x => if x ∈ Um then F.Gh x (N.fs S ω) ψ else F.G x ψ with hw
          have h1 : (∏ x ∈ U 𝒴, F.G x (N.fs S ω + ψ)) * ∏ x ∈ 𝒟, F.Gh x (N.fs S ω) ψ ≤
              ∏ x ∈ O, w x := by
            rw [hO, prod_union h𝒟𝒴.symm]
            refine mul_le_mul (prod_le_prod (fun x _ => (F.G_pos _ _).le) fun x hx => ?_)
              (prod_le_prod (fun x _ => zero_le_one.trans (F.one_le_Gh _ _ _)) fun x hx => ?_)
              (prod_nonneg fun x _ => zero_le_one.trans (F.one_le_Gh _ _ _))
              (prod_nonneg fun x _ => ?_)
            · by_cases hU : x ∈ Um
              · simp only [hw, if_pos hU]; exact F.G_le_Gh _ _ _
              · simp only [hw, if_neg hU]
                exact (hG2 x (mem_sdiff.2 ⟨mem_union_left _ hx, hU⟩) ω ψ).le
            · simp only [hw, if_pos (h𝒟 hx)]; exact le_rfl
            · simp only [hw]; split_ifs
              · exact zero_le_one.trans (F.one_le_Gh _ _ _)
              · exact (F.G_pos _ _).le
          refine h1.trans (le_of_eq ?_)
          rw [← prod_inter_mul_prod_sdiff O Um, mul_comm]
          congr 1
          · exact prod_congr rfl fun x hx => by simp only [hw, if_neg (mem_sdiff.1 hx).2]
          · exact prod_congr rfl fun x hx => by simp only [hw, if_pos (mem_inter.1 hx).2]
      _ = _ := by rw [prod_Gh]; ring
  have hlev1 : ∀ x ∈ O1, x.lev = i := fun x hx => h.um_lev x (mem_inter.1 hx).2
  have hreg := fun φ => hB1.all N S hlev1 φ
  -- 可测性
  have hmg : Measurable fun r : 𝔽 × N.Ω => gg K V Vt 𝒴 𝒟 (N.fs S r.2) r.1 :=
    gg_meas (fun X hX => (hK X (h𝒴 hX)).1.meas) (fun x => (hV x).meas) fun x => (hVt x).meas
  have hmω : ∀ φ, Measurable fun ω => gg K V Vt 𝒴 𝒟 (N.fs S ω) φ := fun φ => by
    have h1 : Measurable fun ω : N.Ω => ((φ, ω) : 𝔽 × N.Ω) := measurable_const.prodMk measurable_id
    exact hmg.comp h1
  have hmωc : ∀ φ, Measurable fun ω => ((gg K V Vt 𝒴 𝒟 (N.fs S ω) φ : ℝ) : ℂ) := fun φ =>
    (hmω φ).complex_ofReal
  have hInt : ∀ φ, Integrable (fun ω => gg K V Vt 𝒴 𝒟 (N.fs S ω) φ) N.P := by
    intro φ
    refine ((hreg φ).1.const_mul (A0 * ∏ x ∈ O2, F.G x φ)).mono' (hmω φ).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h1 := (norm_le_J _ _).trans (hJ ω φ 0 (fun x _ => by rw [map_zero]; exact zero_le_one) 0)
    simpa using h1
  refine ⟨hInt, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro φ ψ hφ
    refine integral_congr_ae (Eventually.of_forall fun ω => (hniceg ω).loc φ ψ fun x hx => ?_)
    refine le_antisymm ?_ (apply_nonneg _ _)
    exact (h.p_le (hOΛ hx) _).trans (hφ _ (hZ x hx)).le
  · exact (hmg.stronglyMeasurable.integral_prod_right' (ν := N.P)).measurable
  all_goals
    have hcast : ∀ φ f, (fun s : ℝ => ((∫ ω, gg K V Vt 𝒴 𝒟 (N.fs S ω) (φ + s • f) ∂N.P : ℝ) : ℂ)) =
        fun s : ℝ => ∫ ω, ((gg K V Vt 𝒴 𝒟 (N.fs S ω) (φ + s • f) : ℝ) : ℂ) ∂N.P := fun φ f =>
      funext fun s => integral_ofReal.symm
    have hdom : ∀ φ f, (∀ x ∈ O, F.p x f ≤ 1) → ∀ t₀ : ℝ, ∃ b : N.Ω → ℝ, Integrable b N.P ∧
        ∀ ω, ∀ t ∈ Metric.ball t₀ 1,
          J (fun s : ℝ => ((gg K V Vt 𝒴 𝒟 (N.fs S ω) (φ + s • f) : ℝ) : ℂ)) t ≤ b ω := by
      intro φ f hf t₀
      refine ⟨fun ω => A0 * (Real.exp (F.E O2 0 (φ + (t₀ - 1) • f)) +
          Real.exp (F.E O2 0 (φ + (t₀ + 1) • f))) *
          (Real.exp (F.E O1 (N.fs S ω) (φ + (t₀ - 1) • f)) +
            Real.exp (F.E O1 (N.fs S ω) (φ + (t₀ + 1) • f))),
        ((hreg _).1.add (hreg _).1).const_mul _, fun ω t ht => (hJ ω φ f hf t).trans ?_⟩
      have ht' : |t - t₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hA00) (E_line O1 _ φ f ht')
        (Real.exp_pos _).le (by positivity)
      refine le_trans ?_ (E_line O2 0 φ f ht')
      rw [← prod_Gh]
      refine prod_le_prod (fun x _ => (F.G_pos _ _).le) fun x _ => ?_
      have := F.G_le_Gh x 0 (φ + t • f)
      rwa [zero_add] at this
  · refine sm_int (F := F) O (a := fun ω φ => gg K V Vt 𝒴 𝒟 (N.fs S ω) φ) (fun ω => (hniceg ω).sm) hmω
      (M := fun ω φ => A0 * (∏ x ∈ O2, F.G x φ) * Real.exp (F.E O1 (N.fs S ω) φ))
      (fun ω φ f hf => by simpa only [zero_smul, add_zero] using hJ ω φ f hf 0) fun φ T q₀ => ?_
    refine ⟨fun ω => A0 * (∑ b, Real.exp (F.E O2 0 (φ + T (cor q₀ b)))) *
      ∑ b, Real.exp (F.E O1 (N.fs S ω) (φ + T (cor q₀ b))),
      (integrable_finsetSum _ fun b _ => (hreg _).1).const_mul _, fun ω q hq => ?_⟩
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hA00) (E_sq O1 _ φ T hq)
      (Real.exp_pos _).le (by positivity)
    refine le_trans ?_ (E_sq O2 0 φ T hq)
    rw [← prod_Gh]
    refine prod_le_prod (fun x _ => (F.G_pos _ _).le) fun x _ => ?_
    have := F.G_le_Gh x 0 (φ + T q)
    rwa [zero_add] at this
  · intro φ f hf
    rw [hcast]
    have hf' := hsmall f hf
    have h1 := J_integral_le (μ := N.P)
      (fun s => hmωc (φ + s • f))
      (fun ω t => (hniceg ω).d2 φ f t) (hdom φ f hf') 0
      ((hreg φ).1.const_mul (A0 * ∏ x ∈ O2, F.G x φ))
      (fun ω => by simpa only [zero_smul, add_zero] using hJ ω φ f hf' 0)
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : (∏ x ∈ O2, F.G x φ) * ∏ l ∈ O1.image (up (L := L)), F.G l φ ≤ ∏ l ∈ Z, F.G l φ := by
      have h3 : O1.image (up (L := L)) = O1.image q :=
        image_congr fun x hx => (h.q_um x (mem_inter.1 hx).2).symm
      have h4 : Disjoint O2 (O1.image q) := disjoint_left.2 fun x hx hx' => by
        obtain ⟨h5, h6⟩ := mem_sdiff.1 hx
        exact h.sep x (hOΛ h5) h6 (image_subset_image inter_subset_right hx')
      rw [h3, ← prod_union h4]
      refine F.prod_G_mono (union_subset (fun x hx => ?_) fun x hx => ?_) φ
      · obtain ⟨h5, h6⟩ := mem_sdiff.1 hx
        have h7 := hZ x h5
        rwa [h.q_off x (hOΛ h5) h6] at h7
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact hZ y (mem_inter.1 hy).1
    calc A0 * (∏ x ∈ O2, F.G x φ) * ∫ ω, Real.exp (F.E O1 (N.fs S ω) φ) ∂N.P
        ≤ A0 * (∏ x ∈ O2, F.G x φ) * (2 ^ O1.card * ∏ l ∈ O1.image (up (L := L)), F.G l φ) :=
          mul_le_mul_of_nonneg_left (hreg φ).2 (mul_nonneg hA00 (F.prod_G_nonneg _ _))
      _ = A0 * 2 ^ O1.card * ((∏ x ∈ O2, F.G x φ) * ∏ l ∈ O1.image (up (L := L)), F.G l φ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end

end Flow

end ConformalPhi4
