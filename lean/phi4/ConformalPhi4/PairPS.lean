/-
引理 14.2(b)：由前提得到 `K`、`P` 的成对的界，常数与两组数据无关。
-/
import ConformalPhi4.PairHyp

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster FSp

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}
  {E : FSp F} {T : Crd E} {p : Par} {K_S : ℝ}

/-- `g`、`μ` 与各 Wick 常数的公共的界。 -/
noncomputable def Mc (E : FSp F) (p : Par) : ℝ := (1 + |(L : ℝ) ^ (-(2 * E.dφ))|) * (1 + p.B + 6 * p.B * p.B)

/-- 系数之差的常数。 -/
noncomputable def Mn (E : FSp F) (p : Par) : ℝ := 1 + (Mc E p + 100 * (Mc E p ^ 2 + Mc E p ^ 3))

lemma Mc_ge (hB : 0 ≤ p.B) : 1 + p.B + 6 * p.B * p.B ≤ Mc E p :=
  le_mul_of_one_le_left (by positivity) (by have := abs_nonneg ((L : ℝ) ^ (-(2 * E.dφ))); linarith)

lemma Mc_nn (hB : 0 ≤ p.B) : 0 ≤ Mc E p := (by positivity : (0 : ℝ) ≤ 1 + p.B + 6 * p.B * p.B).trans (Mc_ge hB)

lemma Mn_ge (hB : 0 ≤ p.B) : 1 ≤ Mn E p := by have := Mc_nn (E := E) hB; unfold Mn; linarith [pow_nonneg this 2, pow_nonneg this 3]

lemma Near.mono {δ δ' g μ c g' μ' c' : ℝ} (h : Near δ g μ c g' μ' c') (hδ : δ ≤ δ') : Near δ' g μ c g' μ' c' :=
  ⟨h.c4.trans hδ, h.c2.trans hδ, h.c0.trans hδ⟩

lemma CW.Nr.mono {c c' : CW} {δ δ' : ℝ} (h : c.Nr c' δ) (hδ : δ ≤ δ') : c.Nr c' δ' := by
  have h1 : ∀ {a b : ℝ}, 0 ≤ b → a ≤ δ * b → a ≤ δ' * b := fun hb ha => ha.trans (mul_le_mul_of_nonneg_right hδ hb)
  exact ⟨fun x => (h.C_le x).trans hδ, fun x => h1 (by positivity) (h.C_sub x),
    fun x hx => h1 (by positivity) (h.l1 x hx), fun x hx => h1 (by positivity) (h.l2 x hx),
    fun x hx => h1 (by positivity) (h.l3 x hx)⟩

namespace StepHyp

section

variable {r : Finset Blk → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {ζ : Bool → Ω → 𝔽} {U : Ust 𝔽} {D : Bool → Cov} {δ : ℝ}
  (h : StepHyp E T p r P ζ U D δ)

include h

lemma clg (hp : p.Ok E K_S) (hδ : 0 ≤ δ) : Cl δ (Mc E p) U.g U.g ∧ Cl δ (Mc E p) U.μ U.μ := by
  obtain ⟨h1, h2⟩ := h.gμ hp
  have h3 := Mc_ge (E := E) hp.B0
  have hB := hp.B0
  exact ⟨Cl.same hδ (h1.trans (by nlinarith)), Cl.same hδ (h2.trans (by linarith))⟩

lemma clC0 (hp : p.Ok E K_S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : Cl δ (Mc E p) ((D true).C 0) ((D false).C 0) :=
  (h.clC hp hδ hδ1 0).mono hδ ((by have := hp.B0; nlinarith : 1 + p.B ≤ 1 + p.B + 6 * p.B * p.B).trans (Mc_ge hp.B0))

lemma clct (hp : p.Ok E K_S) (hδ : 0 ≤ δ) : Cl δ (Mc E p) (E.ct (D true)) (E.ct (D false)) := by
  refine ((h.clCp hp hδ 0).cmul hδ ((L : ℝ) ^ (-(2 * E.dφ)))).mono hδ ?_
  have := hp.B0
  exact mul_le_mul (by linarith) (by nlinarith) (by linarith) (by positivity)

lemma nearC (hp : p.Ok E K_S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Near (Mn E p * δ) U.g U.μ ((D true).C 0) U.g U.μ ((D false).C 0) :=
  (near_of hδ (h.clg hp hδ).1 (h.clg hp hδ).2 (h.clC0 hp hδ hδ1)).mono (mul_le_mul_of_nonneg_right
    (by unfold Mn; linarith) hδ)

lemma neart (hp : p.Ok E K_S) (hδ : 0 ≤ δ) :
    Near (Mn E p * δ) U.g U.μ (E.ct (D true)) U.g U.μ (E.ct (D false)) :=
  (near_of hδ (h.clg hp hδ).1 (h.clg hp hδ).2 (h.clct hp hδ)).mono (mul_le_mul_of_nonneg_right
    (by unfold Mn; linarith) hδ)

lemma nrC (hB : 0 ≤ p.B) (hδ : 0 ≤ δ) :
    CW.Nr ⟨(D true).C, U.w1, U.w2, U.w3⟩ ⟨(D false).C, U.w1, U.w2, U.w3⟩ (p.B * δ) :=
  ⟨h.nC, h.nCs, fun x _ => by rw [sub_self, abs_zero]; positivity, fun x _ => by rw [sub_self, abs_zero]; positivity,
    fun x _ => by rw [sub_self, abs_zero]; positivity⟩

end

variable [MeasurableAdd₂ 𝔽]

/-- `K` 的权。 -/
noncomputable def kX (L : ℕ) (p : Par) (r : Finset Blk → ℝ) (X : Finset Blk) : ℝ :=
  (if IsPoly L 0 X ∧ X.card ≤ 2 then p.kQ else 0) + r X

set_option maxHeartbeats 1000000 in
/-- **`Q e^{-V}`、`R`、`P` 的成对的界。** -/
theorem PS_all [MeasurableSMul₂ ℝ 𝔽] (hL : 0 < L) (hB2 : E.B2) (hp : p.Ok E K_S) :
    ∃ C₁ : ℝ, ∃ m : ℕ, ∃ η : ℝ, 0 ≤ C₁ ∧ 0 < η ∧ η ≤ 1 ∧ 108 * (m * η) ^ 2 * p.S ≤ 1 ∧
      ∀ {r : Finset Blk → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ζ : Bool → Ω → 𝔽} {U : Ust 𝔽}
        {D : Bool → Cov} {δ : ℝ}, StepHyp E T p r P ζ U D δ → 0 ≤ δ → δ ≤ 1 → ∀ τ : ℝ, 0 < τ → C₁ * δ * τ ≤ 1 →
        ∀ ω, (∀ X, (∀ x ∈ X, x.lev = 0) →
          F.PS p.n τ X (fun q => U.R X (ζ q.2 ω + q.1)) (fun φ => r X * ∏ x ∈ X, Hw F ζ p.S η m x ω φ) ∧
          F.PS p.n τ X (fun q => E.Kf U (D q.2) X (ζ q.2 ω + q.1))
            (fun φ => kX L p r X * ∏ x ∈ X, Hw F ζ p.S η m x ω φ)) ∧
        ∀ x : Blk, x.lev = 0 → F.PS p.n τ {x} (fun q => Pfun (fun x => E.loc x (cV U.g U.μ ((D q.2).C 0)))
          (fun x => E.loc x (cV U.g U.μ (E.ct (D q.2)))) (ζ q.2 ω) x q.1) fun φ => p.cP * Hw F ζ p.S η m x ω φ := by
  obtain ⟨CQ, eQ, hCQ, hQd⟩ := QV_diff (E := E) hL hB2 hp.g0 p.A hp.B0 p.n
  obtain ⟨CP, eP, hCP, hPd⟩ := P_diff (E := E) hB2 hp.g0 p.A p.n
  set m := eQ + eP + 1 with hm
  have hS := hp.S0
  obtain ⟨η, hη0, hη1, hηS⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 108 * (m * η) ^ 2 * p.S ≤ 1 := by
    have hm0 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; have := Nat.cast_nonneg (α := ℝ) eQ; have := Nat.cast_nonneg (α := ℝ) eP; linarith
    have hq : (1 : ℝ) ≤ 11 * m * (1 + p.S) := by nlinarith
    refine ⟨(11 * m * (1 + p.S))⁻¹, by positivity, inv_le_one_of_one_le₀ hq, ?_⟩
    have e1 : (m : ℝ) * (11 * m * (1 + p.S))⁻¹ = (11 * (1 + p.S))⁻¹ := by field_simp
    rw [e1, inv_pow, mul_assoc, mul_comm (((11 * (1 + p.S)) ^ 2)⁻¹), ← mul_assoc, ← div_eq_mul_inv,
      div_le_one (by positivity)]
    nlinarith [sq_nonneg p.S]
  set M := Mn E p with hM
  have hM1 : 1 ≤ M := Mn_ge hp.B0
  have hM0 : 0 ≤ M := by linarith
  have hBM : p.B ≤ M := by
    have h1 := Mc_ge (E := E) hp.B0
    have h2 := Mc_nn (E := E) hp.B0
    have h3 := hp.B0
    have h4 : 0 ≤ 6 * p.B * p.B := by positivity
    rw [hM, Mn]; linarith [pow_nonneg h2 2, pow_nonneg h2 3]
  have hηm : 0 ≤ η⁻¹ ^ m := by positivity
  have hkQ := hp.kQ0
  have hcP := hp.cP0
  set c1 := 2 * (CQ * M) * η⁻¹ ^ m / p.kQ with hc1
  set c2 := 2 * (CP * M) * η⁻¹ ^ m / p.cP with hc2
  have h1 : 0 ≤ c1 := by positivity
  have h2 : 0 ≤ c2 := by positivity
  refine ⟨2 * η⁻¹ ^ m + c1 + c2, m, η, by positivity, hη0, hη1, hηS, ?_⟩
  intro r Ω _ P ζ U D δ h hδ hδ1 τ hτ hτC ω
  have hδτ : 0 ≤ δ * τ := by positivity
  have t1 : 2 * η⁻¹ ^ m * δ * τ ≤ 1 := by nlinarith [mul_nonneg (add_nonneg h1 h2) hδτ]
  have t2 : c1 * δ * τ ≤ 1 := by nlinarith [mul_nonneg h2 hδτ, mul_nonneg hηm hδτ]
  have t3 : c2 * δ * τ ≤ 1 := by nlinarith [mul_nonneg h1 hδτ, mul_nonneg hηm hδτ]
  have hab : ∀ {s : ℝ} (e : ℕ), 0 ≤ s → ∀ {C : ℝ}, 0 ≤ C →
      C * (M * δ + s) * (1 + s) ^ e ≤ C * M * (δ + s) * (1 + s) ^ e := by
    intro s e hs C hC
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC; nlinarith
  refine ⟨fun X hX => ?_, fun x hx => ?_⟩
  · have hR := R_PS (F := F) h.cou hδ hδ1 hS hη0 hη1 (by omega : 1 ≤ m) hX ω (h.r0 X) (h.Rnice X) (h.Rbd X) hτ t1
    refine ⟨hR, ?_⟩
    have hG0 : ∀ φ, 0 ≤ ∏ x ∈ X, F.G x (ζ true ω + φ) + ∏ x ∈ X, F.G x (ζ false ω + φ) := fun φ =>
      add_nonneg (F.prod_G_nonneg X _) (F.prod_G_nonneg X _)
    have hQ : F.PS p.n τ X (fun q => E.QV 0 X ⟨(D q.2).C, U.w1, U.w2, U.w3⟩ U.g U.μ (ζ q.2 ω + q.1))
        fun φ => (if IsPoly L 0 X ∧ X.card ≤ 2 then p.kQ else 0) * ∏ x ∈ X, Hw F ζ p.S η m x ω φ := by
      by_cases hc : IsPoly L 0 X ∧ X.card ≤ 2
      · simp only [if_pos hc]
        have hd := hQd 0 X ⟨(D true).C, U.w1, U.w2, U.w3⟩ ⟨(D false).C, U.w1, U.w2, U.w3⟩ U.g U.μ U.g U.μ (M * δ)
          (by positivity) (h.ok true) (h.ok false) ((h.nrC hp.B0 hδ).mono (mul_le_mul_of_nonneg_right hBM hδ)) (h.gμ hp).1 (h.gμ hp).1
          (h.good0 true) (h.good0 false) (h.nearC hp hδ hδ1) (ζ true ω) (ζ false ω)
        refine PS_of (C := CQ * M) (e := eQ) hkQ (by positivity) h.cou hδ hδ1 hS hη0 hη1 (by omega) hX ω hG0 (fun φ => ?_)
          (fun b => single_shift hkQ.le (h.hQ b X) b ω) (hd.mono fun φ => ?_) hτ t2
        · have h1 := G_le_Hw (F := F) (ζ := ζ) false X ω φ
          have h2 := G_le_Hw (F := F) (ζ := ζ) true X ω φ
          linarith
        · exact mul_le_mul_of_nonneg_right (hab eQ (F.PX_nonneg X _) hCQ) (hG0 φ)
      · simp only [if_neg hc, zero_mul]
        have hz : ∀ (c : CW) φ, E.QV 0 X c U.g U.μ φ = 0 := by
          intro c φ
          rw [QV]
          split_ifs with hX2
          · rw [Qf_big (by by_contra h3; exact hc ⟨hX2, by omega⟩), zero_mul]
          · rfl
        simp only [hz]
        have h0 : F.BW p.n X (fun _ : 𝔽 => (0 : ℝ)) fun _ => 0 := Fld.BW.zero _ _ fun _ => le_rfl
        exact ⟨h0, h0, by simpa using h0⟩
    have := hQ.add hR
    refine Fld.PS.mono hτ this fun φ => ?_
    rw [kX, add_mul]
  · have hX : ∀ y ∈ ({x} : Finset Blk), y.lev = 0 := fun y hy => by rw [mem_singleton.1 hy, hx]
    have hG0 : ∀ φ, 0 ≤ F.Gh x (ζ true ω) φ + F.Gh x (ζ false ω) φ := fun φ => by
      have h1 := F.one_le_Gh x (ζ false ω) φ
      have h2 := F.one_le_Gh x (ζ true ω) φ
      linarith
    have hd := hPd x U.g U.μ ((D true).C 0) (E.ct (D true)) U.g U.μ ((D false).C 0) (E.ct (D false)) (M * δ)
      (by positivity) (h.good0 true) (h.goodt true) (h.good0 false) (h.goodt false) (h.nearC hp hδ hδ1) (h.neart hp hδ)
      (ζ true ω) (ζ false ω)
    have hfin := PS_of (F := F) (n := p.n) (X := {x}) (k := p.cP) (C := CP * M) (e := eP) (m := m) (τ := τ)
      (Y := fun φ => F.Gh x (ζ true ω) φ + F.Gh x (ζ false ω) φ)
      (a := fun q => Pfun (fun x => E.loc x (cV U.g U.μ ((D q.2).C 0)))
          (fun x => E.loc x (cV U.g U.μ (E.ct (D q.2)))) (ζ q.2 ω) x q.1)
      hcP (by positivity) h.cou hδ hδ1 hS hη0 hη1 (by omega) hX ω hG0
      (fun φ => by rw [prod_singleton]; have := hG0 φ; linarith)
      (fun b => (h.hP b x hx (ζ b ω)).mono fun φ => by
        rw [prod_singleton]
        refine mul_le_mul_of_nonneg_left ?_ hcP.le
        have h1 := F.one_le_Gh x (ζ false ω) φ
        have h2 := F.one_le_Gh x (ζ true ω) φ
        cases b <;> linarith)
      (hd.mono fun φ => by
        have e1 : F.PX {x} (ζ true ω - ζ false ω) = F.p x (ζ true ω - ζ false ω) := sum_singleton _ _
        rw [e1]
        exact mul_le_mul_of_nonneg_right (hab eP (apply_nonneg _ _) hCP) (hG0 φ)) hτ t3
    simpa only [prod_singleton] using hfin

end StepHyp

end

end Flow

end ConformalPhi4
