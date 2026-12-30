/-
两组数据的势之差：`P(Δ, ζ, φ)`、`e^{-Ṽ(Q)}`、`exp(-Ṽ - ∑ z F)`。
-/
import ConformalPhi4.ExpDiff
import ConformalPhi4.Bulk
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Finset MeasureTheory Filter Topology
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace FSp

variable {E : FSp F} {g₀ A : ℝ}

lemma loc_nice {x : Blk} {a : E3 → Fin 6 → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : Coef x a B) (n : ℕ) :
    F.NiceN n {x} (E.loc x a) := by
  have h1 : E.loc x a = (E.locS x).T fun y => ext (a y) := funext fun φ => loc_eq x a φ
  rw [h1]; exact Shape.nice (ha.adm hB) hB n

lemma locC_real (x : Blk) (a : E3 → Fin 6 → ℝ) (φ f : 𝔽) (s : ℝ) :
    E.locC x a φ f s = ((E.loc x a (φ + s • f) : ℝ) : ℂ) := by
  rw [loc_eq]; exact Shape.Tc_real _ φ f s

lemma locC_entire {x : Blk} {a : E3 → Fin 6 → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : Coef x a B) (φ f : 𝔽) :
    Differentiable ℂ (E.locC x a φ f) := Shape.Tc_entire (ha.adm hB) hB φ f

lemma VC_entire (hg₀ : 0 < g₀) {g μ c : ℝ} (h : Good g₀ A g μ c) (X : Finset Blk) (φ f : 𝔽) :
    Differentiable ℂ (E.VC X g μ c φ f) := by
  unfold VC
  exact Differentiable.fun_sum fun x _ => locC_entire h.A_nonneg (h.coef hg₀ x) φ f

lemma VC_real (X : Finset Blk) (g μ c : ℝ) (φ f : 𝔽) (s : ℝ) :
    E.VC X g μ c φ f s = ((∑ x ∈ X, E.loc x (cV g μ c) (φ + s • f) : ℝ) : ℂ) := by
  rw [VC]; push_cast; exact sum_congr rfl fun x _ => locC_real x _ φ f s

lemma G_le_Gh' (x : Blk) (ζ φ : 𝔽) : F.G x φ ≤ F.Gh x ζ φ := Real.exp_le_exp.2 (by
  have := F.Q_nonneg x (ζ + φ); have := F.Q_nonneg x ζ; have := F.A_nonneg x ζ; linarith)

lemma nice_shiftN [MeasurableAdd 𝔽] {n : ℕ} {X : Finset Blk} {a : 𝔽 → ℝ} (ha : F.NiceN n X a) (ζ : 𝔽) :
    F.NiceN n X fun φ => a (ζ + φ) :=
  ⟨fun φ ψ h2 => ha.loc _ _ fun x hx => by rw [add_sub_add_left_eq_sub]; exact h2 x hx,
    ha.meas.comp (measurable_const_add ζ), fun φ f => by
      have h1 : Fld.ln (fun φ => a (ζ + φ)) φ f = Fld.ln a (ζ + φ) f := by
        funext s; simp only [Fld.ln, add_assoc]
      rw [h1]; exact ha.sm _ f⟩

/-- **`P` 之差。** -/
theorem P_diff [MeasurableAdd 𝔽] (hB : E.B2) (hg₀ : 0 < g₀) (A : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∃ e : ℕ, 0 ≤ C ∧ ∀ (x : Blk) (g μ c ct g' μ' c' ct' δ : ℝ), 0 ≤ δ →
      Good g₀ A g μ c → Good g₀ A g μ ct → Good g₀ A g' μ' c' → Good g₀ A g' μ' ct' →
      Near δ g μ c g' μ' c' → Near δ g μ ct g' μ' ct' → ∀ ζ ζ' : 𝔽,
        F.BW n {x} (fun φ => Pfun (fun x => E.loc x (cV g μ c)) (fun x => E.loc x (cV g μ ct)) ζ x φ -
            Pfun (fun x => E.loc x (cV g' μ' c')) (fun x => E.loc x (cV g' μ' ct')) ζ' x φ)
          fun φ => C * (δ + F.p x (ζ - ζ')) * (1 + F.p x (ζ - ζ')) ^ e * (F.Gh x ζ φ + F.Gh x ζ' φ) := by
  obtain ⟨C, e, hC, h⟩ := MV_diff hB 1 hg₀ A (zero_le_one (α := ℝ)) 0
  refine ⟨6 * C, e, by positivity, ?_⟩
  intro x g μ c ct g' μ' c' ct' δ hδ G1 G2 G1' G2' N1 N2 ζ ζ'
  have hA := G1.A_nonneg
  have hnV : ∀ {g μ c : ℝ}, Good g₀ A g μ c → F.NiceN n {x} (E.loc x (cV g μ c)) := fun h =>
    loc_nice hA (h.coef hg₀ x) n
  refine ⟨(((nice_shiftN (hnV G1) ζ).neg.exp).sub (hnV G2).neg.exp).sub
    (((nice_shiftN (hnV G1') ζ').neg.exp).sub (hnV G2').neg.exp), fun φ f hf => ?_⟩
  set s := F.p x (ζ - ζ') with hs
  have hs0 : 0 ≤ s := apply_nonneg _ _
  set H : ℂ → ℂ := fun z => (Complex.exp (-E.VC {x} g μ c (ζ + φ) f z) -
      Complex.exp (-E.VC {x} g' μ' c' (ζ' + φ) f z)) -
    (Complex.exp (-E.VC {x} g μ ct φ f z) - Complex.exp (-E.VC {x} g' μ' ct' φ f z)) with hH
  have hHd : Differentiable ℂ H :=
    (((VC_entire hg₀ G1 {x} (ζ + φ) f).neg.cexp).sub (VC_entire hg₀ G1' {x} (ζ' + φ) f).neg.cexp).sub
      (((VC_entire hg₀ G2 {x} φ f).neg.cexp).sub (VC_entire hg₀ G2' {x} φ f).neg.cexp)
  set W := F.Gh x ζ φ + F.Gh x ζ' φ with hW
  have hW0 : 0 ≤ W := by
    have h1 := F.one_le_Gh x ζ φ; have h2 := F.one_le_Gh x ζ' φ; rw [hW]; linarith
  have hb : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖H z‖ ≤ 3 * C * (δ + s) * (1 + s) ^ e * W := by
    intro z hz
    have h1 := h {x} (by simp) g μ c g' μ' c' δ hδ G1 G1' N1 (ζ + φ) (ζ' + φ) f hf z hz 1 1 (by simp)
      (by rw [sub_self, norm_zero]; have := F.PX_nonneg {x} (ζ + φ - (ζ' + φ)); positivity)
    have h2 := h {x} (by simp) g μ ct g' μ' ct' δ hδ G2 G2' N2 φ φ f hf z hz 1 1 (by simp)
      (by rw [sub_self, norm_zero]; have := F.PX_nonneg {x} (φ - φ); positivity)
    simp only [one_mul, Fld.PX, sum_singleton, prod_singleton, sub_self, map_zero, add_zero, one_pow, mul_one,
      add_sub_add_right_eq_sub] at h1 h2
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have e1 : F.G x (ζ + φ) + F.G x (ζ' + φ) ≤ W := add_le_add (F.G_le_Gh x ζ φ) (F.G_le_Gh x ζ' φ)
    have e2 : F.G x φ + F.G x φ ≤ 2 * W := by
      have h3 := G_le_Gh' (F := F) x ζ φ
      have h4 := F.one_le_Gh x ζ' φ
      rw [hW]; linarith
    have e3 : 1 ≤ (1 + s) ^ e := one_le_pow₀ (by linarith)
    have e4 : C * (δ + s) * (1 + s) ^ e * (F.G x (ζ + φ) + F.G x (ζ' + φ)) ≤ C * (δ + s) * (1 + s) ^ e * W :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    have e5 : C * δ * (F.G x φ + F.G x φ) ≤ C * (δ + s) * (1 + s) ^ e * (2 * W) := by
      refine mul_le_mul ?_ e2 (by have := F.G_pos x φ; positivity) (by positivity)
      calc C * δ ≤ C * (δ + s) := by gcongr; linarith
        _ ≤ C * (δ + s) * (1 + s) ^ e := le_mul_of_one_le_right (by positivity) e3
    linarith
  have hj := Jn_entire hHd (by positivity) hb n
  have hl : Fld.ln (fun φ => Pfun (fun x => E.loc x (cV g μ c)) (fun x => E.loc x (cV g μ ct)) ζ x φ -
      Pfun (fun x => E.loc x (cV g' μ' c')) (fun x => E.loc x (cV g' μ' ct')) ζ' x φ) φ f = fun s : ℝ => H s := by
    funext t
    simp only [hH, VC_real, sum_singleton, Fld.ln, Pfun, add_assoc]
    push_cast; ring
  rw [hl]
  refine hj.trans (le_of_eq ?_)
  ring

/-- **`e^{-Ṽ(Q)}` 之差**：不需要调节子。 -/
theorem E_diff (hg₀ : 0 < g₀) (A : ℝ) (n N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : Finset Blk, Q.card ≤ N → ∀ (g μ c g' μ' c' δ : ℝ), 0 ≤ δ →
      Good g₀ A g μ c → Good g₀ A g' μ' c' → Near δ g μ c g' μ' c' →
      ∀ φ f : 𝔽, (∀ x ∈ Q, F.p x f ≤ 1) →
        Jn n (Fld.ln (fun φ => Real.exp (-∑ x ∈ Q, E.loc x (cV g μ c) φ) -
          Real.exp (-∑ x ∈ Q, E.loc x (cV g' μ' c') φ)) φ f) 0 ≤ C * δ := by
  set c₁ := g₀ / 2 * E.h ^ 4 with hc₁
  have hh := E.h_pos
  have hc₁0 : 0 < c₁ := by positivity
  set cu : ℝ := 8 * (2 * E.h) ^ 4 + (1 / 2 + 2 * (2 * E.h) ^ 2) + 1 with hcu
  have hcu0 : 0 ≤ cu := by positivity
  set C₀ : ℝ := N * |Cst A g₀ E.h| with hC₀
  refine ⟨2 * (Real.exp C₀ * (10 * E.h ^ 4 / c₁ + N * cu)), by positivity, ?_⟩
  intro Q hQ g μ c g' μ' c' δ hδ hG hG' hN φ f hf
  have hA := hG.A_nonneg
  set H : ℂ → ℂ := fun z => Complex.exp (-E.VC Q g μ c φ f z) - Complex.exp (-E.VC Q g' μ' c' φ f z) with hH
  have hHd : Differentiable ℂ H := (VC_entire hg₀ hG Q φ f).neg.cexp.sub (VC_entire hg₀ hG' Q φ f).neg.cexp
  have hq := qX_nonneg (E := E) Q φ
  have hlow : ∀ {g μ c : ℝ}, Good g₀ A g μ c → ∀ z : ℂ, ‖z‖ ≤ 2 →
      (-E.VC Q g μ c φ f z).re ≤ C₀ - c₁ * E.qX Q φ := by
    intro g μ c h z hz
    rw [Complex.neg_re, VC, Complex.re_sum]
    have h2 : c₁ * E.qX Q φ - Q.card * |Cst A g₀ E.h| ≤ ∑ x ∈ Q, (E.locC x (cV g μ c) φ f z).re := by
      rw [qX, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      refine sum_le_sum fun x hx => ?_
      have h3 := stab (E := E) hg₀ h.lo h.hi h.c2 h.c0 (φ := φ) (hf x hx) hz
      have := le_abs_self (Cst A g₀ E.h)
      rw [← hc₁] at h3; linarith
    have h4 : (Q.card : ℝ) * |Cst A g₀ E.h| ≤ C₀ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (abs_nonneg _)
    linarith
  have hd : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖-E.VC Q g μ c φ f z - -E.VC Q g' μ' c' φ f z‖ ≤
      δ * (10 * E.h ^ 4 * E.qX Q φ + N * cu) := by
    intro z hz
    rw [neg_sub_neg, ← norm_neg, neg_sub, VC, VC, ← sum_sub_distrib]
    have h1 : ∀ x ∈ Q, ‖E.locC x (cV g μ c) φ f z - E.locC x (cV g' μ' c') φ f z‖ ≤
        δ * (10 * E.h ^ 4 * E.q x φ + cu) := by
      intro x hx
      rw [locC_sub (hG.coef hg₀ x) (hG'.coef hg₀ x) hA]
      have hco : Coef x (fun y i => cV g μ c y i - cV g' μ' c' y i) δ :=
        ⟨fun i => by
          show Measurable fun _ : E3 => cV g μ c 0 i - cV g' μ' c' 0 i
          exact measurable_const, fun y _ i => near_cV hδ hN y i⟩
      have h2 := upper (E := E) (A4 := δ) (A2 := δ) (A1 := 0) (A0 := δ) (η := 1) hco hδ
        (fun y _ => near_cV hδ hN y 0) (fun y _ => near_cV hδ hN y 1)
        (fun y _ => by simp [cV]) (fun y _ => near_cV hδ hN y 5) one_pos (φ := φ) (hf x hx) hz
      refine h2.trans (le_of_eq ?_)
      rw [Cup, hcu]; ring
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hcu0)) hδ
    exact_mod_cast hQ
  have hb : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖H z‖ ≤ Real.exp C₀ * (10 * E.h ^ 4 / c₁ + N * cu) * δ := by
    intro z hz
    refine (cexp_sub_le (hlow hG z hz) (hlow hG' z hz)).trans ((mul_le_mul_of_nonneg_left (hd z hz)
      (Real.exp_pos _).le).trans ?_)
    set t := E.qX Q φ with ht
    have e1 : Real.exp (-(c₁ * t)) * t ≤ 1 / c₁ := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one_div, le_div_iff₀ hc₁0]
      have := Real.add_one_le_exp (c₁ * t); linarith
    have e2 : Real.exp (-(c₁ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hc₁0.le hq; linarith)
    rw [sub_eq_add_neg, Real.exp_add]
    calc Real.exp C₀ * Real.exp (-(c₁ * t)) * (δ * (10 * E.h ^ 4 * t + N * cu))
        = Real.exp C₀ * δ * (10 * E.h ^ 4 * (Real.exp (-(c₁ * t)) * t) + Real.exp (-(c₁ * t)) * (N * cu)) := by ring
      _ ≤ Real.exp C₀ * δ * (10 * E.h ^ 4 * (1 / c₁) + 1 * (N * cu)) := by gcongr
      _ = _ := by ring
  have hj := Jn_entire hHd (by positivity) hb n
  have hl : Fld.ln (fun φ => Real.exp (-∑ x ∈ Q, E.loc x (cV g μ c) φ) -
      Real.exp (-∑ x ∈ Q, E.loc x (cV g' μ' c') φ)) φ f = fun s : ℝ => H s := by
    funext t
    simp only [hH, VC_real, Fld.ln]
    push_cast; rfl
  rw [hl]
  exact hj.trans (le_of_eq (by ring))

/-! ### 相邻两层的四次项 -/

/-- `L · l` 是 `l` 的子块之并。 -/
lemma smul_cb (hodd : Odd L) {j : ℕ} {l : Blk} (hl : l.lev = j + 1) :
    (L : ℝ) • cb l = ⋃ x ∈ kids L {l}, cb x := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hodd.pos
  obtain ⟨m, hm⟩ := hodd
  have hmR : (L : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hL2 : (L : ℤ) / 2 = m := by omega
  have hkid : ∀ x : Blk, x ∈ kids L {l} ↔ up (L := L) x = l := fun x => by
    rw [mem_kids ⟨m, hm⟩ (i := j) (A := {l}) fun y hy => by rw [mem_singleton.1 hy, hl], mem_singleton]
  ext y
  simp only [Set.mem_iUnion, exists_prop, hkid]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨j, fun k => ⌊((L : ℝ) • u) k + 1 / 2⌋⟩, Blk.ext (by simp [up, hl]) (funext fun k => ?_), fun k => ?_⟩
    · obtain ⟨h1, h2⟩ := hu k
      simp only [up, par, Pi.smul_apply, smul_eq_mul, hL2]
      have h3 : ((L : ℤ) * l.pos k - m : ℤ) ≤ ⌊(L : ℝ) * u k + 1 / 2⌋ := by
        rw [Int.le_floor]; push_cast; rw [hmR] at *; nlinarith
      have h4 : ⌊(L : ℝ) * u k + 1 / 2⌋ < (L : ℤ) * l.pos k + m + 1 := by
        rw [Int.floor_lt]; push_cast; rw [hmR] at *; nlinarith
      have hLz : (0 : ℤ) < L := by omega
      have h5 : (L : ℤ) = 2 * m + 1 := by omega
      rw [Int.ediv_eq_iff_of_pos hLz]
      constructor <;> nlinarith
    · have h1 := Int.floor_le (((L : ℝ) • u) k + 1 / 2)
      have h2 := Int.lt_floor_add_one (((L : ℝ) • u) k + 1 / 2)
      constructor <;> · simp only; linarith
  · rintro ⟨x, hx, hy⟩
    refine ⟨(L : ℝ)⁻¹ • y, fun k => ?_, by
      show (L : ℝ) • ((L : ℝ)⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hLp.ne', one_smul]⟩
    obtain ⟨h1, h2⟩ := hy k
    have h3 : l.pos k = (x.pos k + m) / L := by rw [← hx]; simp only [up, par, hL2]
    have hLz : (0 : ℤ) < L := by omega
    have h4 : (L : ℤ) * l.pos k ≤ x.pos k + m := by
      rw [h3]; exact Int.mul_ediv_self_le hLz.ne'
    have h5 : x.pos k + m < (L : ℤ) * l.pos k + L := by
      rw [h3]; have := Int.lt_mul_ediv_self_add (x := x.pos k + m) hLz; linarith
    have h4' : (L : ℝ) * l.pos k ≤ x.pos k + m := by exact_mod_cast h4
    have h5' : (x.pos k : ℝ) + m + 1 ≤ L * l.pos k + L := by exact_mod_cast h5
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · rw [le_inv_mul_iff₀ hLp]; nlinarith
    · rw [inv_mul_lt_iff₀ hLp]; nlinarith

lemma cb_disj {i : ℕ} {S : Finset Blk} (hS : ∀ x ∈ S, x.lev = i) : (S : Set Blk).PairwiseDisjoint cb := by
  intro x hx x' hx' hne
  refine Set.disjoint_left.2 fun y hy hy' => hne (Blk.ext ((hS x hx).trans (hS x' hx').symm) (funext fun k => ?_))
  obtain ⟨h1, h2⟩ := hy k
  obtain ⟨h3, h4⟩ := hy' k
  have h5 : (x.pos k : ℝ) < x'.pos k + 1 := by linarith
  have h6 : (x'.pos k : ℝ) < x.pos k + 1 := by linarith
  have h5' : x.pos k < x'.pos k + 1 := by exact_mod_cast h5
  have h6' : x'.pos k < x.pos k + 1 := by exact_mod_cast h6
  omega

/-- 标度因子。 -/
noncomputable def kap (E : FSp F) : ℝ := ((L : ℝ) ^ E.dφ) ^ 4 * ((L : ℝ) ^ 3)⁻¹

lemma kap_nonneg (E : FSp F) : 0 ≤ E.kap := by unfold kap; positivity

lemma q_up (hodd : Odd L) {j : ℕ} {l : Blk} (hl : l.lev = j + 1) (φ : 𝔽) :
    E.q l φ = E.kap * E.qX (kids L {l}) φ := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hodd.pos
  have hlev : ∀ x ∈ kids L {l}, x.lev = j := fun x hx => by
    have h1 := (mem_kids hodd (i := j) (A := {l}) fun y hy => by rw [mem_singleton.1 hy, hl]).1 hx
    rw [mem_singleton] at h1
    have h2 : (up (L := L) x).lev = j + 1 := by rw [h1, hl]
    simpa [up] using h2
  have h1 : ∀ y : E3, E.evj l.lev y φ = (L : ℝ) ^ E.dφ * E.evj j ((L : ℝ) • y) φ := by
    intro y
    rw [hl, evj, evj, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_add hLp, smul_smul, ← pow_succ]
    congr 2
    push_cast; ring
  rw [q, qX, kap]
  simp only [h1, mul_pow]
  rw [integral_const_mul]
  have h2 := Measure.setIntegral_comp_smul_of_pos (volume : Measure E3) (fun y => E.evj j y φ ^ 4) (cb l) hLp
  rw [h2, smul_cb hodd hl, integral_biUnion_finset _ (fun x _ => cb_meas x) (cb_disj hlev)
    (fun x hx => by have := quart_int (E := E) x φ; rw [hlev x hx] at this; exact this)]
  have h3 : ∀ x ∈ kids L {l}, E.q x φ = E.h⁻¹ ^ 4 * ∫ y in cb x, E.evj j y φ ^ 4 := fun x hx => by
    rw [q, hlev x hx]
  rw [sum_congr rfl h3, ← mul_sum]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### 抽取函数 -/

/-- 抽取函数：`l` 上的局部泛函（来自 `F_Q`）加 `l` 的子块上的局部泛函（来自 `F_R`）。 -/
noncomputable def Fl (E : FSp F) (l : Blk) (aQ : E3 → Fin 6 → ℝ) (aR : Blk → Fin 6 → ℝ) (φ : 𝔽) : ℝ :=
  E.loc l aQ φ + ∑ x ∈ kids L {l}, E.loc x (fun _ => aR x) φ

/-- 抽取函数的系数的大小：`ω₄` 是四次项的，`ω₁` 是 `φ ∂φ` 项的。 -/
structure Fco (l : Blk) (aQ : E3 → Fin 6 → ℝ) (aR : Blk → Fin 6 → ℝ) (B ω₄ ω₁ : ℝ) : Prop where
  cQ : Coef l aQ B
  cR : ∀ x ∈ kids L {l}, ∀ i, |aR x i| ≤ B
  q4 : ∀ y ∈ cb l, |aQ y 0| ≤ ω₄
  r4 : ∀ x ∈ kids L {l}, |aR x 0| ≤ ω₄
  q1 : ∀ y ∈ cb l, |aQ y 2| ≤ ω₁ ∧ |aQ y 3| ≤ ω₁ ∧ |aQ y 4| ≤ ω₁
  r1 : ∀ x ∈ kids L {l}, |aR x 2| ≤ ω₁ ∧ |aR x 3| ≤ ω₁ ∧ |aR x 4| ≤ ω₁

/-- 抽取的小性条件（附录 B 的 B11 的前提中，`F` 的系数乘 `R` 仍小）。 -/
structure Fsm (E : FSp F) (g₀ R D K_S ω₄ ω₁ : ℝ) : Prop where
  s1 : R * D * (8 * ω₄) * (E.kap + 1) ≤ g₀ / 16
  s2 : R * D * (6 * ω₁ * E.h ^ 2) * (D + 1) * K_S * (E.kap + 1) ≤ g₀ / 2 * E.h ^ 4 / 4
  s3 : R * D * (6 * ω₁ * E.h ^ 2) * (D + 1) * K_S ≤ 1 / 4

/-- 复化。 -/
noncomputable def FlC (E : FSp F) (l : Blk) (aQ : E3 → Fin 6 → ℝ) (aR : Blk → Fin 6 → ℝ) (φ f : 𝔽) (z : ℂ) : ℂ :=
  E.locC l aQ φ f z + ∑ x ∈ kids L {l}, E.locC x (fun _ => aR x) φ f z

lemma coR {l x : Blk} {aQ : E3 → Fin 6 → ℝ} {aR : Blk → Fin 6 → ℝ} {B ω₄ ω₁ : ℝ} (h : Fco (L := L) l aQ aR B ω₄ ω₁)
    (hx : x ∈ kids L {l}) : Coef x (fun _ => aR x) B := ⟨fun _ => measurable_const, fun _ _ i => h.cR x hx i⟩

lemma Fl_nice {l : Blk} {aQ : E3 → Fin 6 → ℝ} {aR : Blk → Fin 6 → ℝ} {B ω₄ ω₁ : ℝ} (hodd : Odd L) {j : ℕ}
    (hl : l.lev = j + 1) (hB : 0 ≤ B) (h : Fco (L := L) l aQ aR B ω₄ ω₁) (n : ℕ) : F.NiceN n {l} (E.Fl l aQ aR) := by
  refine (loc_nice hB h.cQ n).add (Fld.NiceN.sum _ fun x hx => (loc_nice hB (coR h hx) n).up fun y hy => ?_)
  rw [mem_singleton.1 hy]
  exact (mem_kids hodd (i := j) (A := {l}) fun y hy => by rw [mem_singleton.1 hy, hl]).1 hx

lemma FlC_real (l : Blk) (aQ : E3 → Fin 6 → ℝ) (aR : Blk → Fin 6 → ℝ) (φ f : 𝔽) (s : ℝ) :
    E.FlC l aQ aR φ f s = ((E.Fl l aQ aR (φ + s • f) : ℝ) : ℂ) := by
  rw [FlC, Fl, locC_real]
  push_cast
  congr 1
  exact sum_congr rfl fun x _ => locC_real x _ φ f s

lemma FlC_entire {l : Blk} {aQ : E3 → Fin 6 → ℝ} {aR : Blk → Fin 6 → ℝ} {B ω₄ ω₁ : ℝ} (hB : 0 ≤ B)
    (h : Fco (L := L) l aQ aR B ω₄ ω₁) (φ f : 𝔽) : Differentiable ℂ (E.FlC l aQ aR φ f) := by
  unfold FlC
  exact (locC_entire hB h.cQ φ f).fun_add (Differentiable.fun_sum fun x hx => locC_entire hB (coR h hx) φ f)

set_option maxHeartbeats 1000000 in
/-- 抽取函数的相对上界。 -/
theorem FlC_upper (hodd : Odd L) {j : ℕ} {R D K_S B ω₄ ω₁ : ℝ} (hg₀ : 0 < g₀) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hKS : 0 ≤ K_S) (hS : ∀ x φ, F.p x φ ^ 2 ≤ K_S * (1 + F.Q x φ + E.q x φ)) (hB : 0 ≤ B) (hω₄ : 0 ≤ ω₄)
    (hω₁ : 0 ≤ ω₁) (hω₁B : ω₁ ≤ B) (hω₄B : ω₄ ≤ B) (hs : Fsm E g₀ R D K_S ω₄ ω₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Blk), l.lev = j + 1 → ((kids L {l}).card : ℝ) ≤ D →
      ∀ (aQ : E3 → Fin 6 → ℝ) (aR : Blk → Fin 6 → ℝ), Fco (L := L) l aQ aR B ω₄ ω₁ →
      ∀ φ f : 𝔽, F.p l f ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 2 →
        R * D * ‖E.FlC l aQ aR φ f z‖ ≤ g₀ / 4 * E.h ^ 4 * E.qX (kids L {l}) φ + F.Q l φ / 4 + C := by
  have hh := E.h_pos
  have hκ := E.kap_nonneg
  set RD := R * D with hRD
  have hRD0 : 0 ≤ RD := mul_nonneg hR hD
  -- `η` 充分小
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ RD * (8 * B * η) * (E.kap + 1) ≤ g₀ / 16 := by
    refine ⟨g₀ / 16 / (RD * (8 * B) * (E.kap + 1) + 1), by positivity, ?_⟩
    have h1 : 0 < RD * (8 * B) * (E.kap + 1) + 1 := by positivity
    calc _ = (RD * (8 * B) * (E.kap + 1)) * (g₀ / 16) / (RD * (8 * B) * (E.kap + 1) + 1) := by ring
      _ ≤ g₀ / 16 := by rw [div_le_iff₀ h1]; nlinarith
  set cu := Cup B B B B η E.h with hcu
  have hcu0 : 0 ≤ cu := by unfold cu Cup; positivity
  refine ⟨RD * (1 + D) * cu + 1 / 4, by positivity, ?_⟩
  intro l hl hcard aQ aR h φ f hf z hz
  set K := kids L {l} with hK
  have hup : ∀ x ∈ K, up (L := L) x = l := fun x hx => by
    have h1 := (mem_kids hodd (i := j) (A := {l}) fun y hy => by rw [mem_singleton.1 hy, hl]).1 hx
    rwa [mem_singleton] at h1
  have hpl : ∀ ψ, ∀ x ∈ K, F.p x ψ ≤ F.p l ψ := fun ψ x hx => by
    have := F.p_up x ψ; rwa [hup x hx] at this
  have hCupm : ∀ {a4 a1 : ℝ}, 0 ≤ a1 → a4 ≤ B → a1 ≤ B → Cup a4 B a1 B η E.h ≤ cu := by
    intro a4 a1 h1 h2 h3
    rw [hcu]; unfold Cup; gcongr
  have hcoefm : ∀ {a4 a1 : ℝ}, a1 ≤ B → 8 * a4 + 2 * (B + 3 * a1) * η ≤ 8 * a4 + 8 * B * η := by
    intro a4 a1 h1; nlinarith
  -- `F_Q`
  have b1 : ‖E.locC l aQ φ f z‖ ≤ (8 * ω₄ + 8 * B * η) * E.h ^ 4 * E.q l φ + 6 * ω₁ * E.h ^ 2 * F.p l φ ^ 2 + cu := by
    refine (upper (E := E) h.cQ hB h.q4 (fun y hy => h.cQ.bd y hy 1) h.q1 (fun y hy => h.cQ.bd y hy 5) hη0 hf hz).trans ?_
    have h1 := mul_le_mul_of_nonneg_right (hcoefm (a4 := ω₄) hω₁B) (by have := E.q_nonneg l φ; positivity : 0 ≤ E.h ^ 4 * E.q l φ)
    have h2 := hCupm hω₁ hω₄B hω₁B
    linarith
  -- `F_R`
  have b2 : ∀ x ∈ K, ‖E.locC x (fun _ => aR x) φ f z‖ ≤
      (8 * ω₄ + 8 * B * η) * E.h ^ 4 * E.q x φ + 6 * ω₁ * E.h ^ 2 * F.p l φ ^ 2 + cu := by
    intro x hx
    refine (upper (E := E) (coR h hx) hB (fun _ _ => h.r4 x hx) (fun _ _ => h.cR x hx 1) (fun _ _ => h.r1 x hx)
      (fun _ _ => h.cR x hx 5) hη0 ((hpl f x hx).trans hf) hz).trans ?_
    have h1 := mul_le_mul_of_nonneg_right (hcoefm (a4 := ω₄) hω₁B) (by have := E.q_nonneg x φ; positivity : 0 ≤ E.h ^ 4 * E.q x φ)
    have h2 := hCupm hω₁ hω₄B hω₁B
    have h3 : F.p x φ ^ 2 ≤ F.p l φ ^ 2 := pow_le_pow_left₀ (apply_nonneg _ _) (hpl φ x hx) 2
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 6 * ω₁ * E.h ^ 2)
    linarith
  set t := E.qX K φ with ht
  have ht0 : 0 ≤ t := qX_nonneg K φ
  have hq : E.q l φ = E.kap * t := q_up hodd hl φ
  have b3 : ‖E.FlC l aQ aR φ f z‖ ≤ (8 * ω₄ + 8 * B * η) * E.h ^ 4 * ((E.kap + 1) * t) +
      (1 + D) * (6 * ω₁ * E.h ^ 2 * F.p l φ ^ 2 + cu) := by
    refine (norm_add_le _ _).trans ((add_le_add b1 (norm_sum_le_of_le _ b2)).trans ?_)
    simp only [add_assoc]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hq]
    have h1 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 6 * ω₁ * E.h ^ 2 * F.p l φ ^ 2 + cu)
    have h2 : ∑ x ∈ K, E.q x φ = t := rfl
    rw [h2]; linarith
  have hQ := F.Q_nonneg l φ
  have b4 := hS l φ
  rw [hq] at b4
  have b5 : RD * ‖E.FlC l aQ aR φ f z‖ ≤ RD * (8 * ω₄) * (E.kap + 1) * (E.h ^ 4 * t) +
      RD * (8 * B * η) * (E.kap + 1) * (E.h ^ 4 * t) +
      RD * (6 * ω₁ * E.h ^ 2) * (D + 1) * (K_S * (1 + F.Q l φ + E.kap * t)) + RD * (1 + D) * cu := by
    refine (mul_le_mul_of_nonneg_left b3 hRD0).trans ?_
    have h1 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ RD * (6 * ω₁ * E.h ^ 2) * (D + 1))
    linarith
  have hh4 : 0 ≤ E.h ^ 4 * t := by positivity
  have c1 := mul_le_mul_of_nonneg_right hs.s1 hh4
  have c2 := mul_le_mul_of_nonneg_right hη hh4
  have c3 := mul_le_mul_of_nonneg_right hs.s3 (by linarith : 0 ≤ 1 + F.Q l φ)
  have c4 : RD * (6 * ω₁ * E.h ^ 2) * (D + 1) * K_S * (E.kap * t) ≤ g₀ / 2 * E.h ^ 4 / 4 * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs.s2 ht0)
    have h1 : 0 ≤ RD * (6 * ω₁ * E.h ^ 2) * (D + 1) * K_S := by positivity
    have h2 : E.kap * t ≤ (E.kap + 1) * t := by nlinarith
    calc _ ≤ RD * (6 * ω₁ * E.h ^ 2) * (D + 1) * K_S * ((E.kap + 1) * t) := mul_le_mul_of_nonneg_left h2 h1
      _ = _ := by ring
  rw [← hRD] at c1 c3
  linarith

end FSp

end Flow

end ConformalPhi4
