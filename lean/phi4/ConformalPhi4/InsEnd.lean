/-
引理 15.7 的末端：`|𝒵_J[w](Φ)| ≤ N(w) 𝒵_J(Φ)`，`Φ` 正则。

挖去聚合物 `X` 之后的气体与整个气体之比 `≤ ∏_X e^{V} · 2^{2 D |X|}`（逐块去掉，`GasLog.good_ratio`），
它与调节子一起被 `M₁^{|X|}` 吸收。
-/
import ConformalPhi4.InsIter
import ConformalPhi4.Prop155

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace GasLog

open Polymer Cluster Extraction Step Jet IterDiff ActBound Ins

open Classical in
section

variable {ι : Type*} {T : ι → ι → Prop} {Λ : Finset ι} {D : ℕ} {ζ : Finset ι → ℝ} {θ ρ : ℝ}

lemma HypR.toHyp {z : Finset ι → ℝ → ℂ} (h : HypR T Λ D z ζ θ ρ) : Hyp T Λ D z ζ θ := by
  refine ⟨h.refl, h.symm, h.deg, h.d2, h.bd, fun b hb => le_trans (sum_le_sum fun Y hY => ?_)
    (h.sum b hb), h.θ_le⟩
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _)
    ((J_nonneg _ _).trans (h.bd Y (mem_powerset.1 (mem_filter.1 hY).1)))
  exact le_mul_of_one_le_left (by positivity) h.ρ_gt.le

/-- 实值的比值。 -/
lemma ratio_real {a : Finset ι → ℝ} (h : HypR T Λ D (fun Y _ => ((a Y : ℝ) : ℂ)) ζ θ ρ)
    {A : Finset ι} (hA : A ⊆ Λ) : Xi T a (Λ \ A) ≤ 2 ^ A.card * Xi T a Λ := by
  have hH := h.toHyp
  have h1 := (norm_le_J _ _).trans (good_ratio hH A Λ hA fun X' hX' => good hH X' hX')
  have h2 : 0 < Xi T a Λ := Xi_pos (a := fun Y _ => a Y) h Λ subset_rfl
  simp only [Xs] at h1
  rw [← Xi_ofReal, ← Xi_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs] at h1
  have h3 := (le_abs_self _).trans h1
  rwa [← div_eq_mul_inv, div_le_iff₀ h2] at h3

/-- 与 `X` 接触的块。 -/
noncomputable def nbr (T : ι → ι → Prop) (Λ X : Finset ι) : Finset ι := Λ.filter fun y => ∃ x ∈ X, T x y

lemma card_nbr (hdeg : ∀ x ∈ Λ, (Λ.filter (T x)).card ≤ D) {X : Finset ι} (hX : X ⊆ Λ) :
    (nbr T Λ X).card ≤ D * X.card := by
  have h1 : nbr T Λ X ⊆ X.biUnion fun x => Λ.filter (T x) := fun y hy => by
    obtain ⟨h2, x, hx, h3⟩ := mem_filter.1 hy
    exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨h2, h3⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun x hx => hdeg x (hX hx)).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm]

/-- 挖去 `X` 之后的气体。 -/
lemma gOut_eq (hrefl : ∀ x, T x x) {v : ι → ℝ} (hv : ∀ x, v x ≠ 0) (K : Finset ι → ℝ)
    {X : Finset ι} (hX : X ⊆ Λ) : gOut T Λ v K X =
      (∏ x ∈ Λ \ X, v x) * Xi T (fun Y => (∏ x ∈ Y, v x)⁻¹ * K Y) (Λ \ nbr T Λ X) := by
  have hXn : X ⊆ nbr T Λ X := fun x hx => mem_filter.2 ⟨hX hx, x, hx, hrefl x⟩
  have h1 : gOut T Λ v K X = (∏ x ∈ nbr T Λ X \ X, v x) * gasOn T (Λ \ nbr T Λ X) v K := by
    rw [gOut, gasOn, mul_sum]
    have h2 : (fams T Λ).filter (fun ℬ => ∀ Y ∈ ℬ, Apart T X Y) = fams T (Λ \ nbr T Λ X) := by
      ext ℬ
      simp only [mem_filter, mem_fams]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine ⟨fun Y hY y hy => Finset.mem_sdiff.2 ⟨h3 Y hY hy, fun h6 => ?_⟩, h4⟩
        obtain ⟨_, x, hx, h7⟩ := mem_filter.1 h6
        exact h5 Y hY x hx y hy h7
      · rintro ⟨h3, h4⟩
        exact ⟨⟨fun Y hY => (h3 Y hY).trans Finset.sdiff_subset, h4⟩, fun Y hY x hx y hy h7 =>
          (Finset.mem_sdiff.1 (h3 Y hY hy)).2
            (mem_filter.2 ⟨(Finset.mem_sdiff.1 (h3 Y hY hy)).1, x, hx, h7⟩)⟩
    rw [h2]
    refine sum_congr rfl fun ℬ hℬ => ?_
    have h3 : U ℬ ⊆ Λ \ nbr T Λ X := U_sub (mem_fams.1 hℬ).1
    rw [← mul_assoc]
    congr 1
    rw [← prod_union]
    · refine prod_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨h4, h5, h6⟩
        by_cases h7 : x ∈ nbr T Λ X
        · exact Or.inl ⟨h7, h5⟩
        · exact Or.inr ⟨⟨h4, h7⟩, h6⟩
      · rintro (⟨h4, h5⟩ | ⟨⟨h4, h5⟩, h6⟩)
        · exact ⟨(mem_filter.1 h4).1, h5, fun h6 => (Finset.mem_sdiff.1 (h3 h6)).2 h4⟩
        · exact ⟨h4, fun h7 => h5 (hXn h7), h6⟩
    · rw [disjoint_left]
      intro x h4 h5
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h5).1).2 (Finset.mem_sdiff.1 h4).1
  have h2 := gasOn_const T hrefl (Λ \ nbr T Λ X) (fun _ => 1) v (fun l _ => hv l) K
  simp only [mul_one] at h2
  rw [h1, h2, ← mul_assoc, ← prod_union]
  · congr 1
    · refine prod_congr ?_ fun _ _ => rfl
      ext x
      simp only [Finset.mem_sdiff, mem_union]
      constructor
      · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
        · exact ⟨(mem_filter.1 h4).1, h5⟩
        · exact ⟨h4, fun h6 => h5 (hXn h6)⟩
      · rintro ⟨h4, h5⟩
        by_cases h7 : x ∈ nbr T Λ X
        · exact Or.inl ⟨h7, h5⟩
        · exact Or.inr ⟨h4, h7⟩
    · rw [gasOn, Xi]
      exact sum_congr rfl fun _ _ => by rw [prod_const_one, one_mul]
  · rw [disjoint_left]
    intro x h4 h5
    exact (Finset.mem_sdiff.1 h5).2 (Finset.mem_sdiff.1 h4).1

end

end GasLog

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice Ins ActBound GasLog

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L}

namespace Bulk

variable {B : Bulk F} {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {x₀ : Blk}
  {κ₀ cP R M₁ M a β n C₁ ρ : ℝ} {i : ℕ}

attribute [local irreducible] Dg

/-- **末端的界。** -/
theorem InsZ_end (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R) (h : Levels L Om)
    (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β) (he : SmallEnd L C₁ M₁ β ρ)
    (h0 : x₀ ∈ act Om 0) (hV0 : ∀ x, F.Nice {x} (V0 x)) (hi : 1 ≤ i)
    {w : Finset Blk → 𝔽 → ℝ} {ω : Finset Blk → ℝ} (hw : InsF F Om x₀ M₁ i w ω n) {Φ : 𝔽}
    (hΦ : B.Reg C₁ (tl L Om i) Φ) :
    0 < B.ZZ Om V0 i Φ ∧ |B.InsZ Om V0 x₀ i w Φ| ≤ n * B.ZZ Om V0 i Φ := by
  have hrefl : ∀ x, Tch L x x := tch_refl h.odd.pos
  have hf0 : ∀ x ∈ tl L Om i, F.p x (0 : 𝔽) ≤ 1 := fun x _ => by rw [map_zero]; exact zero_le_one
  have hH := hypR hB hE hR h hs he hV0 subset_rfl hΦ hf0
  simp only [smul_zero, add_zero] at hH
  set a : Finset Blk → ℝ := fun Z => B.zz Om V0 i Z Φ with ha
  have hXi : 0 < Xi (Tch L) a (tl L Om i) := Xi_pos (a := fun Y _ => a Y) hH _ subset_rfl
  have hZ := ZZ_eq (B := B) (Om := Om) (V0 := V0) hrefl i Φ
  have hZ0 : 0 < B.ZZ Om V0 i Φ := by rw [hZ]; exact mul_pos (Real.exp_pos _) hXi
  refine ⟨hZ0, ?_⟩
  rw [InsZ_eq h h0]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ X ∈ (polys (tl L Om i)).filter (fun X => yv L Om x₀ i ∈ X),
      |w X Φ * gOut (Tch L) (tl L Om i) (fun x => Real.exp (-B.Vv V0 x Φ))
        (fun Y => B.Kv Om V0 i Y Φ) X| ≤ gw (γl Om M₁ i) X * ω X * B.ZZ Om V0 i Φ := by
    intro X hX
    obtain ⟨hXp, hyX⟩ := mem_filter.1 hX
    have hXt := (mem_polys.1 hXp).1
    have hω0 := hw.num.nonneg X
    have hv := (hw.bd X hXp hyX).val Φ
    by_cases hX0 : ∃ x ∈ X, x.lev = 0
    · obtain ⟨x, hx, hx0⟩ := hX0
      have h1 : ω X = 0 := hw.num.lev0 X x hx hx0 fun h2 => by
        have := (mem_mg.1 h2).1; omega
      rw [h1, zero_mul] at hv
      rw [abs_nonpos_iff.1 hv, zero_mul, abs_zero, h1, mul_zero, zero_mul]
    push Not at hX0
    have hgo := gOut_eq (T := Tch L) (Λ := tl L Om i) hrefl
      (v := fun x => Real.exp (-B.Vv V0 x Φ)) (fun x => (Real.exp_pos _).ne')
      (fun Y => B.Kv Om V0 i Y Φ) hXt
    have ha' : (fun Y => (∏ x ∈ Y, Real.exp (-B.Vv V0 x Φ))⁻¹ * B.Kv Om V0 i Y Φ) = a := by
      funext Y
      rw [ha, ← prod_inv_distrib, mul_comm]
      show _ = B.zz Om V0 i Y Φ
      rw [zz]
      congr 1
      exact prod_congr rfl fun x _ => by rw [Real.exp_neg, inv_inv]
    rw [ha'] at hgo
    have hAsub : nbr (Tch L) (tl L Om i) X ⊆ tl L Om i := filter_subset _ _
    have hr := ratio_real hH hAsub
    have hpos1 : 0 < Xi (Tch L) a (tl L Om i \ nbr (Tch L) (tl L Om i) X) :=
      Xi_pos (a := fun Y _ => a Y) hH _ Finset.sdiff_subset
    have hc := card_nbr (T := Tch L) (Λ := tl L Om i) (D := 2 * Dg L) (fun x hx => deg_tl h i hx) hXt
    have hr2 : Xi (Tch L) a (tl L Om i \ nbr (Tch L) (tl L Om i) X) ≤
        (2 ^ (2 * Dg L)) ^ X.card * Xi (Tch L) a (tl L Om i) := by
      refine hr.trans (mul_le_mul_of_nonneg_right ?_ hXi.le)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hc
    -- 权
    have hp : ∏ x ∈ tl L Om i \ X, Real.exp (-B.Vv V0 x Φ) =
        Real.exp (-∑ x ∈ tl L Om i, B.Vv V0 x Φ) * ∏ x ∈ X, Real.exp (B.Vv V0 x Φ) := by
      rw [← sum_neg_distrib, Real.exp_sum, ← prod_sdiff hXt, mul_assoc, ← prod_mul_distrib,
        prod_eq_one (s := X) fun x _ => by rw [← Real.exp_add]; simp, mul_one]
    -- 调节子
    have hreg : (∏ x ∈ X, F.G x Φ) * ∏ x ∈ X, Real.exp (B.Vv V0 x Φ) ≤ C₁ ^ X.card := by
      rw [← prod_mul_distrib, ← prod_const]
      refine prod_le_prod (fun x _ => mul_nonneg (F.G_pos _ _).le (Real.exp_pos _).le) fun x hx => ?_
      have h1 := hΦ x (hXt hx) (Nat.one_le_iff_ne_zero.2 (hX0 x hx)) 0
        (by rw [map_zero]; exact zero_le_one)
      simp only [smul_zero, add_zero] at h1
      rw [Vv, if_neg (hX0 x hx)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (F.G_pos _ _).le) h1
      have h2 := Jet.norm_le_J (fun _ : ℝ => ((Real.exp (B.V x Φ) : ℝ) : ℂ)) 0
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h2
    have hgw : (2 ^ (2 * Dg L)) ^ X.card * C₁ ^ X.card ≤ gw (γl Om M₁ i) X := by
      have hC1 := he.C₁_ge
      have h2 : (1 : ℝ) ≤ 2 ^ (2 * Dg L) := one_le_pow₀ (by norm_num)
      rw [← mul_pow, gw, ← prod_const]
      refine prod_le_prod (fun _ _ => by positivity) fun x _ => ?_
      have h3 : 2 ^ (2 * Dg L) * C₁ ≤ M₁ := by
        refine le_trans ?_ he.M₁_ge
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) he.ρ1.le
      refine h3.trans ?_
      unfold γl; split_ifs
      · have := he.M1; nlinarith
      · exact le_rfl
    set E := Real.exp (-∑ x ∈ tl L Om i, B.Vv V0 x Φ) with hEdef
    have hE0 : 0 < E := Real.exp_pos _
    set P := ∏ x ∈ X, Real.exp (B.Vv V0 x Φ) with hP
    have hP0 : 0 < P := prod_pos fun _ _ => Real.exp_pos _
    set G := ∏ x ∈ X, F.G x Φ with hG
    have hG0 : 0 ≤ G := F.prod_G_nonneg _ _
    have hC10 : 0 ≤ C₁ ^ X.card := pow_nonneg (zero_le_one.trans he.C₁_ge) _
    rw [hgo, hp, abs_mul, abs_of_pos (mul_pos (mul_pos hE0 hP0) hpos1), hZ]
    calc _ ≤ ω X * G * (E * P * ((2 ^ (2 * Dg L)) ^ X.card * Xi (Tch L) a (tl L Om i))) :=
          mul_le_mul hv (mul_le_mul_of_nonneg_left hr2 (mul_pos hE0 hP0).le)
            (mul_pos (mul_pos hE0 hP0) hpos1).le (mul_nonneg hω0 hG0)
      _ = (G * P) * ((2 ^ (2 * Dg L)) ^ X.card * (ω X * (E * Xi (Tch L) a (tl L Om i)))) := by ring
      _ ≤ C₁ ^ X.card * ((2 ^ (2 * Dg L)) ^ X.card * (ω X * (E * Xi (Tch L) a (tl L Om i)))) :=
          mul_le_mul_of_nonneg_right hreg (mul_nonneg (by positivity)
            (mul_nonneg hω0 (mul_pos hE0 hXi).le))
      _ = ((2 ^ (2 * Dg L)) ^ X.card * C₁ ^ X.card) * (ω X * (E * Xi (Tch L) a (tl L Om i))) := by ring
      _ ≤ gw (γl Om M₁ i) X * (ω X * (E * Xi (Tch L) a (tl L Om i))) :=
          mul_le_mul_of_nonneg_right hgw (mul_nonneg hω0 (mul_pos hE0 hXi).le)
      _ = _ := by ring
  refine (sum_le_sum key).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right (le_trans (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
    fun X _ _ => mul_nonneg (gw_nonneg (one_le_γl he.M1 i) X) (hw.num.nonneg X)) hw.num.sum) hZ0.le
  obtain ⟨h1, h2⟩ := mem_filter.1 hX
  exact mem_filter.2 ⟨mem_powerset.2 (mem_polys.1 h1).1, h2⟩

end Bulk

end

end Flow

end ConformalPhi4
