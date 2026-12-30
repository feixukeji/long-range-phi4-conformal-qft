/-
引理 14.2(b)：抽取系数 `α̃_P` 的两组之差。一致的界写成族：`UC δ a a'` 指存在 `M`，对一切指标
`|a i|, |a' i| ≤ M`、`|a i - a' i| ≤ M δ i`。
-/
import ConformalPhi4.PairPS

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster FSp

/-- 一致的成对的界。 -/
def UC {I : Type*} (δ a a' : I → ℝ) : Prop := ∃ M : ℝ, ∀ i, Cl (δ i) M (a i) (a' i)

namespace UC

variable {I J : Type*} {δ a a' b b' : I → ℝ}

lemma nn (h : UC δ a a') (hδ : ∀ i, 0 ≤ δ i) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, Cl (δ i) M (a i) (a' i) := by
  obtain ⟨M, h⟩ := h
  exact ⟨|M|, abs_nonneg _, fun i => (h i).mono (hδ i) (le_abs_self M)⟩

lemma comp (h : UC δ a a') (f : J → I) : UC (fun j => δ (f j)) (fun j => a (f j)) fun j => a' (f j) :=
  h.imp fun _ h i => h (f i)

lemma same (hδ : ∀ i, 0 ≤ δ i) {M : ℝ} (h : ∀ i, |a i| ≤ M) : UC δ a a := ⟨M, fun i => Cl.same (hδ i) (h i)⟩

lemma const (hδ : ∀ i, 0 ≤ δ i) (c : ℝ) : UC δ (fun _ => c) fun _ => c := same hδ fun _ => le_rfl

lemma add (h : UC δ a a') (h' : UC δ b b') : UC δ (fun i => a i + b i) fun i => a' i + b' i := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, h'⟩ := h'; exact ⟨_, fun i => (h i).add (h' i)⟩

lemma sub (h : UC δ a a') (h' : UC δ b b') : UC δ (fun i => a i - b i) fun i => a' i - b' i := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, h'⟩ := h'; exact ⟨_, fun i => (h i).sub (h' i)⟩

lemma neg (h : UC δ a a') : UC δ (fun i => -a i) fun i => -a' i := by
  obtain ⟨M, h⟩ := h; exact ⟨_, fun i => (h i).neg⟩

lemma mul (h : UC δ a a') (h' : UC δ b b') : UC δ (fun i => a i * b i) fun i => a' i * b' i := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, h'⟩ := h'; exact ⟨_, fun i => (h i).mul (h' i)⟩

lemma pow (hδ : ∀ i, 0 ≤ δ i) (h : UC δ a a') (n : ℕ) : UC δ (fun i => a i ^ n) fun i => a' i ^ n := by
  obtain ⟨M, h⟩ := h; exact ⟨_, fun i => (h i).pow (hδ i) n⟩

lemma exp (hδ : ∀ i, 0 ≤ δ i) (h : UC δ a a') : UC δ (fun i => Real.exp (a i)) fun i => Real.exp (a' i) := by
  obtain ⟨M, h⟩ := h; exact ⟨_, fun i => (h i).exp (hδ i)⟩

lemma sum (hδ : ∀ i, 0 ≤ δ i) {β : Type*} {s : I → Finset β} {N : ℕ} (hs : ∀ i, (s i).card ≤ N) {a a' : I → β → ℝ}
    (h : ∃ M : ℝ, ∀ i, ∀ j ∈ s i, Cl (δ i) M (a i j) (a' i j)) :
    UC δ (fun i => ∑ j ∈ s i, a i j) fun i => ∑ j ∈ s i, a' i j := by
  obtain ⟨M, h⟩ := h
  refine ⟨N * |M|, fun i => ?_⟩
  exact (Cl.sum (s i) fun j hj => (h i j hj).mono (hδ i) (le_abs_self M)).mono (hδ i)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs i) (abs_nonneg M))

lemma integral (hδ : ∀ i, 0 ≤ δ i) {α : Type*} [MeasurableSpace α] {m : I → Measure α} [∀ i, IsFiniteMeasure (m i)]
    {V : ℝ} (hV : ∀ i, (m i).real Set.univ ≤ V) {a a' : I → α → ℝ} (ha : ∀ i, AEStronglyMeasurable (a i) (m i))
    (ha' : ∀ i, AEStronglyMeasurable (a' i) (m i))
    (h : ∃ M : ℝ, ∀ i, ∀ᵐ x ∂(m i), Cl (δ i) M (a i x) (a' i x)) :
    UC δ (fun i => ∫ x, a i x ∂(m i)) fun i => ∫ x, a' i x ∂(m i) := by
  obtain ⟨M, h⟩ := h
  exact ⟨V * |M|, fun i => Cl.integral (hV i) (abs_nonneg M) (hδ i) (ha i) (ha' i)
    ((h i).mono fun x hx => hx.mono (hδ i) (le_abs_self M))⟩

end UC

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

/-- 满足前提的一切数据。 -/
structure Dat (E : FSp F) (T : Crd E) (p : Par) where
  r : Finset Blk → ℝ
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  ζ : Bool → Ω → 𝔽
  U : Ust 𝔽
  D : Bool → Cov
  δ : ℝ
  δ0 : 0 < δ
  δ1 : δ ≤ 1
  h : StepHyp E T p r P ζ U D δ

attribute [instance] Dat.mΩ Dat.pr

variable {E : FSp F} {T : Crd E} {p : Par} {K_S : ℝ}

/-- 带一个小集。 -/
abbrev DX (E : FSp F) (T : Crd E) (p : Par) := {q : Dat E T p × Finset Blk // IsPoly L 0 q.2 ∧ q.2.card ≤ 8}

namespace Dat

lemma δn (q : Dat E T p) : 0 ≤ q.δ := q.δ0.le

lemma r_le (hL : 0 < L) (q : Dat E T p) {X : Finset Blk} (hX : IsPoly L 0 X) : q.r X ≤ p.κR := by
  obtain ⟨x, hx⟩ := hX.1.1
  have h1 := q.h.rsum X hX.2 x
  have h2 : ((L : ℝ) ^ 5) ^ X.card * q.r X ≤
      ∑ X' ∈ X.powerset.filter (fun X' => x ∈ X'), ((L : ℝ) ^ 5) ^ X'.card * q.r X' :=
    single_le_sum (f := fun X' : Finset Blk => ((L : ℝ) ^ 5) ^ X'.card * q.r X')
      (fun X' _ => mul_nonneg (by positivity) (q.h.r0 X')) (mem_filter.2 ⟨mem_powerset_self X, hx⟩)
  have h3 : (1 : ℝ) ≤ ((L : ℝ) ^ 5) ^ X.card := one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hL))
  exact (le_mul_of_one_le_left (q.h.r0 X) h3).trans (h2.trans h1)

variable [MeasurableAdd₂ 𝔽]

/-- 导数由 `Jn` 控制。 -/
lemma iter_le {n m : ℕ} (hm : m ≤ n) (g : ℝ → ℂ) (t : ℝ) : ‖iteratedDeriv m g t‖ ≤ m.factorial * Jn n g t := by
  have h1 : ‖iteratedDeriv m g t‖ / m.factorial ≤ Jn n g t :=
    single_le_sum (f := fun m : ℕ => ‖iteratedDeriv m g t‖ / (m.factorial : ℝ)) (fun m _ => by positivity)
      (mem_range.2 (by omega))
  rwa [div_le_iff₀ (by positivity), mul_comm] at h1

/-- **`R^♯` 在零场处的导数。** -/
theorem jets [MeasurableSMul₂ ℝ 𝔽] (hL : 0 < L) (hB2 : E.B2) (hp : p.Ok E K_S) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (q : Dat E T p) (X : Finset Blk), IsPoly L 0 X → X.card ≤ 8 → ∀ f : 𝔽, (∀ x ∈ X, F.p x f ≤ 1) →
      ∀ m ≤ 4, Cl q.δ J (rj q.P (q.ζ true) q.U X f m) (rj q.P (q.ζ false) q.U X f m) := by
  obtain ⟨C₁, m₁, η, hC₁, hη0, hη1, hηS, hall⟩ := StepHyp.PS_all (T := T) hL hB2 hp
  set W : ℝ := p.κR * (2 ^ 10) ^ 8 with hW
  have hκ := hp.κ0
  have hW0 : 0 ≤ W := by positivity
  refine ⟨24 * W * (C₁ + 1), by positivity, ?_⟩
  intro q X hX hX8 f hf m hm
  have hδ := q.δ0
  set τ : ℝ := ((C₁ + 1) * q.δ)⁻¹ with hτ
  have hτ0 : 0 < τ := by positivity
  have hτC : C₁ * q.δ * τ ≤ 1 := by
    rw [hτ, ← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith
  have hPS := Fld.PS.integral (F := F) (P := q.P) (fun ω => ((hall q.h hδ.le q.δ1 τ hτ0 hτC ω).1 X hX.2).1)
    (fun b => ((q.h.Rnice X).meas).comp (((q.h.cou.ζm b).comp measurable_snd).add measurable_fst))
    (fun φ => ((q.h.cou.HI hη0.le hp.S0 m₁ hηS X hX.2 φ).1).const_mul _)
    (fun ω => (Hw_cvx hη0.le m₁ X ω).smul (q.h.r0 X)) hτ0
  have hWle : ∫ ω, q.r X * ∏ x ∈ X, Hw F q.ζ p.S η m₁ x ω 0 ∂q.P ≤ W := by
    rw [integral_const_mul, hW]
    have h1 := (q.h.cou.HI hη0.le hp.S0 m₁ hηS X hX.2 0).2
    have h2 : ∏ l ∈ X.image (Tiling.up (L := L)), F.G l 0 = 1 := prod_eq_one fun l _ => by
      rw [Fld.G, q.h.cou.Q0, Real.exp_zero]
    rw [h2, mul_one] at h1
    refine mul_le_mul (q.r_le hL hX) (h1.trans (pow_le_pow_right₀ (by norm_num) hX8)) ?_ hκ
    exact integral_nonneg fun ω => prod_nonneg fun x _ => Hw_nonneg hη0.le _ _ _ _
  have hfac : (m.factorial : ℝ) ≤ 24 := by
    have : m.factorial ≤ Nat.factorial 4 := Nat.factorial_le hm
    exact_mod_cast this
  have hmn : m ≤ p.n := hm.trans hp.n4
  have hb : ∀ b, |rj q.P (q.ζ b) q.U X f m| ≤ 24 * W := by
    intro b
    have h1 : Jn p.n (Fld.ln (Rsh q.P (q.ζ b) q.U X) 0 f) 0 ≤ W := by
      cases b
      · exact (hPS.b0.bd 0 f hf).trans hWle
      · exact (hPS.b1.bd 0 f hf).trans hWle
    refine (Complex.abs_re_le_norm _).trans ((iter_le hmn _ 0).trans ?_)
    exact mul_le_mul hfac h1 (Jn_nonneg _ _ _) (by norm_num)
  have h24 : 24 * W ≤ 24 * W * (C₁ + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨(hb true).trans h24, (hb false).trans h24, ?_⟩
  have h2 : rj q.P (q.ζ true) q.U X f m - rj q.P (q.ζ false) q.U X f m =
      (iteratedDeriv m (Fld.ln (fun φ => Rsh q.P (q.ζ true) q.U X φ - Rsh q.P (q.ζ false) q.U X φ) 0 f) 0).re := by
    have c1 : ContDiffAt ℝ m (Fld.ln (Rsh q.P (q.ζ true) q.U X) 0 f) 0 :=
      ((hPS.b1.nice.sm 0 f).of_le (by exact_mod_cast hmn)).contDiffAt
    have c0 : ContDiffAt ℝ m (Fld.ln (Rsh q.P (q.ζ false) q.U X) 0 f) 0 :=
      ((hPS.b0.nice.sm 0 f).of_le (by exact_mod_cast hmn)).contDiffAt
    rw [Fld.ln_sub, rj, rj, ← Complex.sub_re]
    congr 1
    exact (iteratedDeriv_fun_sub c1 c0).symm
  rw [h2]
  refine (Complex.abs_re_le_norm _).trans ((iter_le hmn _ 0).trans ?_)
  have h3 := hPS.df.bd 0 f hf
  have h4 : (∫ ω, q.r X * ∏ x ∈ X, Hw F q.ζ p.S η m₁ x ω 0 ∂q.P) / τ ≤ W * ((C₁ + 1) * q.δ) := by
    rw [hτ, div_inv_eq_mul]; exact mul_le_mul_of_nonneg_right hWle (by positivity)
  have h5 := h3.trans h4
  calc _ ≤ 24 * (W * ((C₁ + 1) * q.δ)) := mul_le_mul hfac h5 (Jn_nonneg _ _ _) (by norm_num)
    _ = _ := by ring

end Dat

end

end Flow

end ConformalPhi4
