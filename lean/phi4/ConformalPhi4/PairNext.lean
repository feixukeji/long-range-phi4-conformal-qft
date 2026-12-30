/-
两组数据下的一步映射之差：把单项的界合起来，再对聚合物求和（权 `M^{|X|}`，`M = L⁵` 就是附录 B 的 `A(X)`）。
-/
import ConformalPhi4.PairStep

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetN Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice ActBound IterDiff Jet Ins

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  {L : ℕ} {F : Fld 𝔽 L} {n i : ℕ} {τ R cP CH : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ζ : Bool → Ω → 𝔽} {V Vt : Bool → Blk → 𝔽 → ℝ}
  {Fn : Bool → Finset Blk → Blk → 𝔽 → ℝ} {K : Bool → Finset Blk → 𝔽 → ℝ} {k : Finset Blk → ℝ}
  {H : Blk → Ω → 𝔽 → ℝ} {A : Finset Blk}

namespace TwoHyp

/-- 合成 `Step.Est`（对成对的范数系）。 -/
theorem est (h : TwoHyp F n i τ R cP CH P ζ V Vt Fn K k H) (hτ : 0 < τ) (hodd : Odd L)
    (hA : ∀ l ∈ A, l.lev = i + 1) (hcP : 0 ≤ cP) (hCH : 1 ≤ CH) (hR : 2 < R) :
    Step.Est (PairBd (F.BdN n) τ) (Tch L) (up (L := L)) (kids L A) ∅ (kids L A) (SmA L A)
      (fun a : Ω → ℝ => ∫ ω, a ω ∂P) (fun (r : 𝔽 × Bool) x => Real.exp (-Vt r.2 x r.1))
      (fun r X ω => K r.2 X (ζ r.2 ω + r.1)) (fun r x ω => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1)
      (fun r W l => Real.exp (Fn r.2 W l r.1)) (fun r W l => Real.exp (-Fn r.2 W l r.1))
      (fun r l => newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt r.2 x r.1))
        (fun W l => Real.exp (Fn r.2 W l r.1)) (SmA L A) l) (fun _ => 1) (64 * CH) cP (ρP n R) k where
  fluct := fun 𝒞 h𝒞 hV hne => h.fluct_pair hτ hodd hA hcP hCH h𝒞 hV hne
  noP := fun _ x hx hx' => absurd hx hx'
  extrPos := fun 𝒲 h𝒲 hne => h.extrPos hτ hodd hA hR h𝒲 hne
  extrNeg := fun 𝒲 h𝒲 hne A' hA' => h.extrNeg hτ hodd hA hR h𝒲 hne hA'
  bdry := fun l _ => by
    have h0 := (pairNormSys (normSysN F n) hτ.le).nonneg_bd {l} (ρP_nonneg n hR)
    have h1 : (fun r : 𝔽 × Bool => P₃ (up (L := L)) (kids L A) (SmA L A)
        (fun x => Real.exp (-Vt r.2 x r.1)) (fun W l => Real.exp (Fn r.2 W l r.1))
        (fun l => newW (vL (up (L := L)) (kids L A) fun x => Real.exp (-Vt r.2 x r.1))
          (fun W l => Real.exp (Fn r.2 W l r.1)) (SmA L A) l) (fun _ => 1) l) = 0 := by
      funext r; rw [P₃, one_mul, sub_self]; rfl
    rw [h1]; exact h0
  noBdry := fun _ l hl hl' => absurd hl hl'
  cst_pos := fun _ => one_pos
  cst_ge := fun _ _ => by norm_num
  cst_one := fun _ _ _ => rfl

variable {E0 : Bool → Blk → ℝ}

/-- 一步之后活动度之差的数值界。 -/
noncomputable def kD (L : ℕ) (CH cP ρ : ℝ) (k : Finset Blk → ℝ) (Z : Finset Blk) : ℝ :=
  8 ^ Z.card * kNew (Tch L) (up (L := L)) (kids L (nb Z)) ∅ (kids L (nb Z)) (SmA L (nb Z)) (64 * CH) cP ρ k Z

/-- **一步之后两组活动度的界与差的界。** -/
theorem next_pair (h : TwoHyp F n i τ R cP CH P ζ V Vt Fn K k H) (hτ : 0 < τ) (hodd : Odd L)
    (hcP : 0 ≤ cP) (hCH : 1 ≤ CH) (hR : 2 < R) (hE0 : ∀ b (l : Blk), |E0 b l| ≤ Real.log 2)
    (hE1 : ∀ l : Blk, |E0 true l - E0 false l| ≤ 1 / τ) {Z : Finset Blk} (hZ : IsPoly L (i + 1) Z) :
    F.PS n τ Z (fun r => nextK L P (ζ r.2) (V r.2) (Vt r.2) (Fn r.2) (E0 r.2) (K r.2) Z r.1)
      fun φ => kD L CH cP (ρP n R) k Z * ∏ l ∈ Z, F.G l φ := by
  have hA : ∀ l ∈ nb Z, l.lev = i + 1 := nb_lev hZ.2
  have hi := image_kids hodd hA
  have hest := h.est hτ hodd hA hcP hCH hR
  have hC : (0 : ℝ) ≤ 64 * CH := by linarith
  have h1 := bd_Knew (pairNormSys (normSysN F n) hτ.le) (tch_refl hodd.pos) hest hC hcP (ρP_nonneg n hR)
    h.hk (Z := Z) (by rw [hi]; exact self_nb Z) (by simp)
  have h2 : (fun r : 𝔽 × Bool => Knew (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L (nb Z))
      (fun a : Ω → ℝ => ∫ ω, a ω ∂P) (fun x => Real.exp (-Vt r.2 x r.1))
      (fun X ω => K r.2 X (ζ r.2 ω + r.1)) (fun x ω => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1)
      (fun W l => Real.exp (Fn r.2 W l r.1)) (fun W l => Real.exp (-Fn r.2 W l r.1))
      (fun l => newW (vL (up (L := L)) (kids L (nb Z)) fun x => Real.exp (-Vt r.2 x r.1))
        (fun W l => Real.exp (Fn r.2 W l r.1)) (SmA L (nb Z)) l) (fun _ => 1) Z) =
      fun r => K₂ (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L (nb Z)) (fun a : Ω → ℝ => ∫ ω, a ω ∂P)
        (fun x => Real.exp (-Vt r.2 x r.1)) (fun X ω => K r.2 X (ζ r.2 ω + r.1))
        (fun x ω => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1)
        (fun W l => Real.exp (Fn r.2 W l r.1)) (fun W l => Real.exp (-Fn r.2 W l r.1)) Z := by
    funext r
    rw [Knew_noBdry hZ.1.1 (by rw [hi]; exact self_nb Z) fun l _ => ?_]
    · simp
    · rw [P₃, one_mul, sub_self]
  rw [h2] at h1
  set kN := kNew (Tch L) (up (L := L)) (kids L (nb Z)) ∅ (kids L (nb Z)) (SmA L (nb Z)) (64 * CH) cP
    (ρP n R) k Z with hkN
  obtain ⟨m, d, hm, hd, hmd, b0, b1, bd⟩ := h1
  have hN := normSysN F n
  have hS : F.PS n τ Z (fun r : 𝔽 × Bool =>
      K₂ (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L (nb Z)) (fun a : Ω → ℝ => ∫ ω, a ω ∂P)
        (fun x => Real.exp (-Vt r.2 x r.1)) (fun X ω => K r.2 X (ζ r.2 ω + r.1))
        (fun x ω => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1)
        (fun W l => Real.exp (Fn r.2 W l r.1)) (fun W l => Real.exp (-Fn r.2 W l r.1)) Z)
      fun φ => kN * ∏ l ∈ Z, F.G l φ := by
    have e1 : m ≤ kN := by nlinarith [mul_nonneg hτ.le hd]
    have e2 : d ≤ kN / τ := by rw [le_div_iff₀ hτ]; nlinarith
    refine ⟨hN.mono b0 e1, hN.mono b1 e1, BW.mono (hN.mono bd e2) fun φ => le_of_eq (by ring)⟩
  -- 真空能
  have hcs : F.PS n τ Z (fun r : 𝔽 × Bool => ∏ l ∈ Z, Real.exp (-E0 r.2 l)) fun _ => 4 ^ Z.card := by
    have h3 : ∀ l ∈ Z, F.PS n τ {l} (fun r : 𝔽 × Bool => Real.exp (-E0 r.2 l)) fun _ => 2 := by
      intro l _
      have e1 : ∀ b, Real.exp (-E0 b l) ≤ 2 := fun b => by
        have := (abs_le.1 (hE0 b l)).1
        calc Real.exp (-E0 b l) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
          _ = 2 := Real.exp_log (by norm_num)
      have e2 : |Real.exp (-E0 true l) - Real.exp (-E0 false l)| ≤ 2 / τ := by
        have e3 : ∀ u v : ℝ, Real.exp u ≤ 2 → Real.exp v ≤ 2 → |Real.exp u - Real.exp v| ≤ 2 * |u - v| := by
          have e4 : ∀ u v : ℝ, Real.exp u ≤ 2 → Real.exp u - Real.exp v ≤ 2 * |u - v| := by
            intro u v hu
            have h5 := Real.add_one_le_exp (v - u)
            have h6 : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add]; congr 1; ring
            have h7 := le_abs_self (u - v)
            have h8 := Real.exp_pos u
            have h9 := abs_nonneg (u - v)
            rw [h6]; nlinarith
          intro u v hu hv
          rw [abs_le]
          have h5 := e4 u v hu
          have h6 := e4 v u hv
          rw [abs_sub_comm v u] at h6
          constructor <;> linarith
        refine (e3 _ _ (e1 true) (e1 false)).trans ?_
        have h5 := hE1 l
        rw [show -E0 true l - -E0 false l = -(E0 true l - E0 false l) by ring, abs_neg]
        calc 2 * |E0 true l - E0 false l| ≤ 2 * (1 / τ) := by linarith
          _ = 2 / τ := by ring
      exact ⟨(BW.const n {l} (Real.exp (-E0 false l))).mono (W' := fun _ => 2) fun _ => by
          rw [abs_of_pos (Real.exp_pos _)]; exact e1 false,
        (BW.const n {l} (Real.exp (-E0 true l))).mono (W' := fun _ => 2) fun _ => by
          rw [abs_of_pos (Real.exp_pos _)]; exact e1 true,
        (BW.const n {l} (Real.exp (-E0 true l) - Real.exp (-E0 false l))).mono (W' := fun _ => 2 / τ)
          fun _ => e2⟩
    refine ((PS.prod hτ Z h3).mono_set fun x hx => ?_).mono hτ fun φ => ?_
    · obtain ⟨y, hy, hxy⟩ := mem_biUnion.1 hx
      rw [mem_singleton.1 hxy]; exact hy
    · rw [prod_const]; norm_num
  have h4 := (hcs.mul hτ hS).mono_set (Y := Z) (union_self Z).subset
  have h5 : (fun r : 𝔽 × Bool => nextK L P (ζ r.2) (V r.2) (Vt r.2) (Fn r.2) (E0 r.2) (K r.2) Z r.1) =
      fun r => (∏ l ∈ Z, Real.exp (-E0 r.2 l)) *
      K₂ (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L (nb Z)) (fun a : Ω → ℝ => ∫ ω, a ω ∂P)
        (fun x => Real.exp (-Vt r.2 x r.1)) (fun X ω => K r.2 X (ζ r.2 ω + r.1))
        (fun x ω => Pfun (V r.2) (Vt r.2) (ζ r.2 ω) x r.1)
        (fun W l => Real.exp (Fn r.2 W l r.1)) (fun W l => Real.exp (-Fn r.2 W l r.1)) Z := by
    funext r
    rw [nextK, ← prod_inv_distrib]
    simp only [Real.exp_neg]
  rw [h5]
  refine h4.mono hτ fun φ => ?_
  have h6 : (2 : ℝ) * 4 ^ Z.card ≤ 8 ^ Z.card := by
    have h7 : (2 : ℝ) ≤ 2 ^ Z.card := le_self_pow₀ (by norm_num) (card_pos.2 hZ.1.1).ne'
    calc (2 : ℝ) * 4 ^ Z.card ≤ 2 ^ Z.card * 4 ^ Z.card := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = 8 ^ Z.card := by rw [← mul_pow]; norm_num
  have h8 : 0 ≤ kN * ∏ l ∈ Z, F.G l φ := mul_nonneg
    (kNew_nonneg hC hcP (ρP_nonneg n hR) h.hk Z) (F.prod_G_nonneg _ _)
  rw [kD, ← hkN, mul_assoc (8 ^ Z.card), mul_assoc 2]
  rw [← mul_assoc 2]
  exact mul_le_mul_of_nonneg_right h6 h8

end TwoHyp

attribute [local irreducible] Dg

/-- **对聚合物求和。** -/
theorem kD_sum (hodd : Odd L) (hL : 180 ≤ L) (hcP : 0 ≤ cP) (hCH : 1 ≤ CH) {ρ : ℝ} (hρ : 0 ≤ ρ) {M κ a : ℝ}
    (hM : (Real.exp 4 * (8 * (64 * CH))) ^ 9 ≤ M) (hk : ∀ X, 0 ≤ k X) (hk0 : ∀ X, ¬ IsPoly L i X → k X = 0)
    (hκ0 : 0 ≤ κ)
    (hκ : ∀ B : Finset Blk, (∀ x ∈ B, x.lev = i) → ∀ y,
      ∑ X ∈ B.powerset.filter (fun X => y ∈ X), M ^ X.card * k X ≤ κ)
    (ha : Dg L * (Real.exp 4 * (8 * (64 * CH))) ^ 9 * κ + Ex (Dg L) (64 * CH) cP ρ (8 * M) ≤ a)
    (hDa : Dg L * a ≤ 1) (hA : ∀ l ∈ A, l.lev = i + 1) (x : Blk) :
    ∑ Z ∈ A.powerset.filter (fun Z => x ∈ Z), M ^ Z.card * TwoHyp.kD L CH cP ρ k Z ≤ a := by
  set C : ℝ := 64 * CH with hC
  have hC1 : 1 ≤ C := by linarith
  set B9 : ℝ := (Real.exp 4 * (8 * C)) ^ 9 with hB9
  have he4 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hB1 : 1 ≤ Real.exp 4 * (8 * C) := by nlinarith
  have hB91 : 1 ≤ B9 := one_le_pow₀ hB1
  have hM1 : 1 ≤ M := hB91.trans hM
  have hD1 := one_le_Dg (L := L)
  have hkl : ∀ y ∈ kids L A, y.lev = i := fun y hy => by
    have := hA _ ((mem_kids hodd hA).1 hy); simpa [up] using this
  have hEx : 0 ≤ Ex (Dg L) C cP ρ (8 * M) := by unfold Ex; positivity
  have hMx : ∀ x, Mx (up (L := L)) (kids L A) ∅ C (fun _ => 8 * M) k x ≤ Dg L * B9 * κ := by
    intro x
    have hterm : ∀ X ∈ (polys (kids L A)).filter (fun X => x ∈ X.image (up (L := L))),
        gw (γe ∅ (fun _ => 8 * M) 4) (X.image (up (L := L))) * (C ^ (X \ ∅).card * k X) ≤
          B9 * (M ^ X.card * k X) := by
      intro X hX
      by_cases hP : IsPoly L i X
      swap
      · rw [hk0 X hP]; simp
      have h1 : gw (γe ∅ (fun _ => 8 * M) 4) (X.image (up (L := L))) =
          (Real.exp 4 * (8 * M)) ^ (X.image (up (L := L))).card := by
        refine gw_const fun x _ => ?_
        unfold γe; rw [if_neg (notMem_empty x), mul_comm]
      have hcard : (X.image (up (L := L))).card ≤ X.card := card_image_le
      rw [h1, Finset.sdiff_empty, ← mul_assoc, ← mul_assoc B9]
      refine mul_le_mul_of_nonneg_right ?_ (hk X)
      have h2 : (Real.exp 4 * (8 * M)) ^ (X.image (up (L := L))).card * C ^ X.card ≤
          (Real.exp 4 * M) ^ (X.image (up (L := L))).card * (8 * C) ^ X.card := by
        have h3 : (8 : ℝ) ^ (X.image (up (L := L))).card ≤ 8 ^ X.card :=
          pow_le_pow_right₀ (by norm_num) hcard
        calc _ = 8 ^ (X.image (up (L := L))).card * ((Real.exp 4 * M) ^ (X.image (up (L := L))).card * C ^ X.card) := by
              rw [show Real.exp 4 * (8 * M) = 8 * (Real.exp 4 * M) by ring, mul_pow]; ring
          _ ≤ 8 ^ X.card * ((Real.exp 4 * M) ^ (X.image (up (L := L))).card * C ^ X.card) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := by rw [mul_pow 8 C]; ring
      refine h2.trans ?_
      by_cases h9 : 9 ≤ X.card
      · have h3 := weight_bulk hodd hL (C := 8 * C) (by linarith) hM hP h9
        have h4 : 0 ≤ (Real.exp 4 * M) ^ (X.image (up (L := L))).card * (8 * C) ^ X.card := by positivity
        exact (le_mul_of_one_le_left h4 hM1).trans h3
      · have h3 : (Real.exp 4 * M) ^ (X.image (up (L := L))).card ≤ (Real.exp 4 * M) ^ X.card :=
          pow_le_pow_right₀ (by nlinarith) hcard
        calc _ ≤ (Real.exp 4 * M) ^ X.card * (8 * C) ^ X.card :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (Real.exp 4 * (8 * C)) ^ X.card * M ^ X.card := by rw [← mul_pow, ← mul_pow]; congr 1; ring
          _ ≤ B9 * M ^ X.card := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
    rw [Mx]
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have h2 := sum_image_le (kids L A) (up (L := L)) (g := fun X => M ^ X.card * k X)
      (fun X => mul_nonneg (by positivity) (hk X)) x
    have h3 : ∑ y ∈ (kids L A).filter (fun y => up (L := L) y = x),
        ∑ X ∈ (kids L A).powerset.filter (fun X => y ∈ X), M ^ X.card * k X ≤ Dg L * κ := by
      refine (sum_le_sum fun y _ => hκ _ hkl y).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hκ0
      by_cases hx : x ∈ (kids L A).image (up (L := L))
      · exact (geomB hodd hL hA).fib x hx
      · rw [filter_false_of_mem fun y hy (he : up (L := L) y = x) => hx (he ▸ mem_image_of_mem _ hy)]
        simp
    calc _ ≤ B9 * (Dg L * κ) := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = _ := by ring
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hi := image_kids hodd hA
  have h1 := num_step (geomB hodd hL hA) hD1 (Sm := SmA L A)
    (fun W hW => by rw [hi]; exact (mem_SmA.1 hW).1) (fun W hW => (mem_SmA.1 hW).2.2)
    (card_SmA_le hodd.pos hA) (γ := fun _ => 8 * M) (fun _ => by linarith) (Γ := 8 * M) (by linarith)
    (fun _ _ => le_rfl) (C := C) (p := cP) (ρ := ρ) (by linarith) hcP hρ hk hDa
    (fun x _ => (add_le_add (hMx x) le_rfl).trans ha) ha0 x
  rw [hi] at h1
  refine le_trans (sum_le_sum fun Z hZ => ?_) (h1.trans ((add_le_add (hMx x) ?_).trans ha))
  · have hZA := mem_powerset.1 (mem_filter.1 hZ).1
    rw [TwoHyp.kD, kNew_nb hodd hA hZA, gw_const (c := 8 * M) (fun _ _ => rfl), mul_pow]
    exact le_of_eq (by ring)
  · split_ifs
    · exact le_rfl
    · exact hEx

end

end Flow

end ConformalPhi4
