import ConformalPhi4.WardClusterTail

/-! 引理 9.6 在有限铺砌上的对数导数。双洞差仅由同时连接两个邻域的连通项贡献。 -/
open Finset Filter Topology
namespace ConformalPhi4.Flow.Bulk

open Tiling Step Jet Cluster Polymer Ins GasLog Classical

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ} {F : Fld 𝔽 L} {B : Bulk F}
  {Om : ℕ → Finset (Fin 3 → ℤ)} {V0 : Blk → 𝔽 → ℝ} {i : ℕ}
  {κ₀ cP R M₁ M a β C₁ ρ : ℝ} {X Y : Finset Blk}

attribute [local irreducible] Dg

/-- 删去 X 后零外源的配分函数比，保留粗场变量。 -/
noncomputable def holeRatio (B : Bulk F) (Om : ℕ → Finset (Fin 3 → ℤ)) (V0 : Blk → 𝔽 → ℝ)
    (i : ℕ) (X : Finset Blk) (φ : 𝔽) : ℝ :=
  gOut (Tch L) (tl L Om i) (fun x => Real.exp (-B.Vv V0 x φ))
    (fun Z => B.Kv Om V0 i Z φ) X / B.ZZ Om V0 i φ

theorem log_holeRatio (h : Levels L Om) (hX : X ⊆ tl L Om i) {φ : 𝔽}
    (hp : ∀ A ⊆ tl L Om i, 0 < Xi (Tch L) (fun Z => B.zz Om V0 i Z φ) A) :
    0 < B.holeRatio Om V0 i X φ ∧
    Real.log (B.holeRatio Om V0 i X φ) = (∑ x ∈ X, B.Vv V0 x φ) -
      holeLog (Tch L) (tl L Om i) (fun Z => B.zz Om V0 i Z φ) (nbr (Tch L) (tl L Om i) X) := by
  have hrefl := tch_refl h.odd.pos
  have he : (fun Y => (∏ x ∈ Y, Real.exp (-B.Vv V0 x φ))⁻¹ * B.Kv Om V0 i Y φ) =
      (fun Y => B.zz Om V0 i Y φ) := by
    funext Y
    rw [← prod_inv_distrib,mul_comm,zz]
    congr 1
    exact prod_congr rfl fun x _ => by rw [Real.exp_neg,inv_inv]
  rw [holeRatio, gOut_eq hrefl (fun _ => (Real.exp_pos _).ne') _ hX,he, ZZ_eq hrefl,
    ← Real.exp_sum, sum_neg_distrib]
  have h₁ := hp ((tl L Om i) \ nbr (Tch L) (tl L Om i) X) sdiff_subset
  have h₂ := hp _ subset_rfl
  have h₃ := mul_pos (Real.exp_pos (-(∑ x ∈ tl L Om i \ X, B.Vv V0 x φ))) h₁
  have h₄ := mul_pos (Real.exp_pos (-(∑ x ∈ tl L Om i, B.Vv V0 x φ))) h₂
  refine ⟨div_pos h₃ h₄,?_⟩
  rw [Real.log_div h₃.ne' h₄.ne',Real.log_mul (Real.exp_pos _).ne' h₁.ne',
    Real.log_mul (Real.exp_pos _).ne' h₂.ne',Real.log_exp,Real.log_exp,holeLog]
  linarith only [sum_sdiff hX (f := fun x => B.Vv V0 x φ)]

lemma nbr_union (T : Blk → Blk → Prop) (Λ X Y : Finset Blk) :
    nbr T Λ (X ∪ Y) = nbr T Λ X ∪ nbr T Λ Y := by
  ext b
  simp only [nbr,mem_filter,mem_union]
  grind

/-- d 为连接两个邻域所需块数的两倍的下界，允许可变尺度的边界块。 -/
theorem terminal_cross_jet (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R)
    (h : Levels L Om) (hs : SmallI2 L κ₀ (2 ^ Dg L) cP (ρR R) M₁ M a β)
    (he : SmallEnd L C₁ M₁ β ρ) (hρ : (↑(2 * Dg L) : ℝ) * (16/ρ * Real.exp 1) ≤ 1)
    (hV0 : ∀ x, F.Nice {x} (V0 x)) {Φ f : 𝔽} (hΦ : B.Reg C₁ (tl L Om i) Φ)
    (hf : ∀ x ∈ tl L Om i, F.p x f ≤ 1)
    (hX : X ⊆ tl L Om i) (hY : Y ⊆ tl L Om i) (hd : Disjoint X Y)
    {d : ℕ} (hsep : ∀ Z ∈ bridges (Tch L) (tl L Om i) (nbr (Tch L) (tl L Om i) X)
      (nbr (Tch L) (tl L Om i) Y), d ≤ 2*Z.card) :
    let r := fun A (s : ℝ) => Real.log (B.holeRatio Om V0 i A (Φ+s • f))
    let u := fun s => ((r (X∪Y) s - r X s - r Y s : ℝ) : ℂ)
    D2at u 0 ∧ Jet.J u 0 ≤ (nbr (Tch L) (tl L Om i) X).card * (6*β*(16/ρ * Real.exp 1)) / 2^d := by
  intro r u
  have hH := hypR hB hE hR h hs he hV0 subset_rfl hΦ hf
  let A := nbr (Tch L) (tl L Om i) X
  let B' := nbr (Tch L) (tl L Om i) Y
  have hjet := crossLog_decay hH (fun Z hn s => zz_zero h hn _) he.β_nonneg hρ A B' hsep
  let v := fun s : ℝ => (crossLog (Tch L) (tl L Om i) (fun Z => B.zz Om V0 i Z (Φ+s • f)) A B' : ℂ)
  have eq : u =ᶠ[𝓝 0] v := by
    filter_upwards [hH.pos_near] with s hp
    have hx := (log_holeRatio h hX hp).2
    have hy := (log_holeRatio h hY hp).2
    have hxy := (log_holeRatio h (union_subset hX hY) hp).2
    unfold u r v A B'
    rw [hxy,hx,hy,nbr_union,sum_union hd,crossLog]
    congr 1; ring
  exact ⟨hjet.1.of_eventuallyEq eq,(J_congr eq).trans_le hjet.2⟩

end ConformalPhi4.Flow.Bulk
