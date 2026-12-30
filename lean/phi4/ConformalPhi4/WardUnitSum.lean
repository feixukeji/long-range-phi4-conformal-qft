import ConformalPhi4.WardPrincipalBound
import ConformalPhi4.WardLayerGas
import ConformalPhi4.InsUnit

/-! The nonempty part of a unit insertion on one homogeneous layer.
The possible attached families are local to X. A finite envelope is used
only to majorize their sum, and has no effect on the coefficients. -/
open Finset
open scoped ENNReal
namespace ConformalPhi4.BMS.Unit
noncomputable section
open Flow Flow.FC Tiling Step Cluster Polymer Extraction ActBound Ins Classical
set_option maxHeartbeats 650000

variable {L : ℕ} {B X Λ : Finset Blk}

def families (L : ℕ) (B X : Finset Blk) :=
  (fat (Tch L) X B).filter fun 𝒜 => B ∪ U 𝒜 = X ∧ 𝒜.Nonempty

lemma info {𝒜 : Finset (Finset Blk)} (h : 𝒜 ∈ families L B X) :
    (∀ Y ∈ 𝒜, Y ∈ polys X ∧ ¬ Apart (Tch L) B Y) ∧ B ∪ U 𝒜 = X ∧ 𝒜.Nonempty := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  obtain ⟨h₅,h₆⟩ := mem_fams.mp h₃
  exact ⟨fun Y hY => ⟨mem_polys.mpr ⟨h₅ Y hY,h₆.1 Y hY⟩,h₄ Y hY⟩,h₂⟩

lemma inside {𝒜 : Finset (Finset Blk)} (h : 𝒜 ∈ families L B X) (hX : X ⊆ Λ) :
    (∀ Y ∈ 𝒜, Y ∈ polys Λ ∧ ¬ Apart (Tch L) B Y) ∧ B ∪ U 𝒜 = X ∧ 𝒜.Nonempty := by
  obtain ⟨h₁,h₂⟩ := info h
  exact ⟨fun Y hY => ⟨mem_polys.mpr ⟨(mem_polys.mp (h₁ Y hY).1).1.trans hX,
    (mem_polys.mp (h₁ Y hY).1).2⟩,(h₁ Y hY).2⟩,h₂⟩

lemma disconnected {M : Type*} [CommRing M] {g : Finset Blk → M}
    (hg : ∀ Y, ¬ Conn (Tch L) Y → g Y = 0) {Z₀ X : Finset Blk} (hZ : Conn (Tch L) Z₀)
    (hX : ¬ Conn (Tch L) X) {𝒜 : Finset (Finset Blk)} (h𝒜 : 𝒜 ∈ families L Z₀ X) :
    ∏ Y ∈ 𝒜, g Y = 0 := by
  obtain ⟨h1, h2, _⟩ := info h𝒜
  by_contra hne
  have h3 : ∀ Y ∈ 𝒜, Conn (Tch L) Y := fun Y hY => by
    by_contra h4; exact hne (prod_eq_zero hY (hg Y h4))
  refine hX ?_
  have h4 : X = supp id (insert Z₀ 𝒜) := by
    rw [← h2, supp, biUnion_insert]; rfl
  rw [h4]
  refine conn_supp ⟨insert_nonempty _ _, fun 𝒮 hs hne hcl => ?_⟩ fun Y hY => ?_
  · have h5 : Z₀ ∈ 𝒮 := by
      by_contra h6
      obtain ⟨Y, hY⟩ := hne
      rcases mem_insert.1 (hs hY) with rfl | hY'
      · exact h6 hY
      · refine hcl Y hY Z₀ (mem_insert_self _ _) h6 (Or.inr fun h7 => (h1 Y hY').2 ?_)
        exact apart_symm (fun _ _ => tch_symm) h7
    refine subset_antisymm hs fun Y hY => ?_
    rcases mem_insert.1 hY with rfl | hY'
    · exact h5
    · by_contra h6
      exact hcl Z₀ h5 Y hY h6 (Or.inr (h1 Y hY').2)
  · rcases mem_insert.1 hY with rfl | hY'
    · exact hZ
    · exact h3 Y hY'

def total (L : ℕ) (k : Finset Blk → ℝ) (B X : Finset Blk) :=
  ∑ 𝒜 ∈ families L B X, (2:ℝ) ^ B.card * ∏ Y ∈ 𝒜, k Y

variable {k : Finset Blk → ℝ} {β : ℝ}

theorem total_sum (ho : Odd L) (hΛ : ∀ x ∈ Λ, x.lev = 0) {γ : Blk → ℝ}
    (hγ : ∀ x, 1 ≤ γ x) (hk : ∀ X, 0 ≤ k X) (hβ : 0 ≤ β)
    (hsum : ∀ x, ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), gw γ X * k X ≤ β)
    (hDβ : 216 * β ≤ 1) {Z₀ : Finset Blk} (hZ : Z₀ ⊆ Λ) (h8 : Z₀.card ≤ 8)
    (S : Finset (Finset Blk)) (hs : ∀ X ∈ S, X ⊆ Λ) :
    ∑ X ∈ S, gw γ X * total L k Z₀ X ≤ gw γ Z₀ * (2 ^ 8 * (432 * β)) := by
  set 𝒯 := (polys Λ).filter fun Y => ¬ Apart (Tch L) Z₀ Y with h𝒯
  set g : Finset Blk → ℝ := fun Y => gw γ Y * k Y with hg
  have hg0 : ∀ Y, 0 ≤ g Y := fun Y => mul_nonneg (gw_nonneg hγ Y) (hk Y)
  have hS0 : ∑ Y ∈ 𝒯, g Y ≤ 216 * β := by
    have h1 : 𝒯 ⊆ Z₀.biUnion fun z => (Λ.filter (Tch L z)).biUnion fun x =>
        Λ.powerset.filter fun X => x ∈ X := by
      intro Y hY
      obtain ⟨h2, h3⟩ := mem_filter.1 hY
      unfold Apart at h3
      push Not at h3
      obtain ⟨z, hz, x, hx, hzx⟩ := h3
      have h4 := (mem_polys.1 h2).1
      exact mem_biUnion.2 ⟨z, hz, mem_biUnion.2 ⟨x, mem_filter.2 ⟨h4 hx, hzx⟩,
        mem_filter.2 ⟨mem_powerset.2 h4, hx⟩⟩⟩
    have h2 : ∀ z ∈ Z₀, ∑ Y ∈ (Λ.filter (Tch L z)).biUnion
        (fun x => Λ.powerset.filter fun X => x ∈ X), g Y ≤ 27 * β := by
      intro z hz
      refine (sum_biUnion_le' hg0 _ _).trans ((sum_le_sum fun x _ => hsum x).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hβ
      have h3 := uniform_degree ho.pos hΛ z (hZ hz)
      calc ((Λ.filter (Tch L z)).card : ℝ) ≤ ((27 : ℕ) : ℝ) := Nat.cast_le.2 h3
        _ = _ := by push_cast; ring
    calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg h1 fun Y _ _ => hg0 Y
      _ ≤ ∑ z ∈ Z₀, 27 * β := (sum_biUnion_le' hg0 _ _).trans (sum_le_sum h2)
      _ = Z₀.card * (27 * β) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 8 * (27 * β) := mul_le_mul_of_nonneg_right (by exact_mod_cast h8)
          (mul_nonneg (by norm_num) hβ)
      _ = _ := by ring
  have hS1 : 0 ≤ ∑ Y ∈ 𝒯, g Y := sum_nonneg fun Y _ => hg0 Y

  have h1 : ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, ∏ Y ∈ 𝒜, g Y ≤ 432 * β := by
    have h2 := prod_one_add (f := g) 𝒯
    have h3 : 𝒯.powerset = insert ∅ (𝒯.powerset.filter Finset.Nonempty) := by
      ext 𝒜
      simp only [mem_insert, mem_filter, mem_powerset]
      constructor
      · intro h4
        rcases 𝒜.eq_empty_or_nonempty with h5 | h5
        · exact Or.inl h5
        · exact Or.inr ⟨h4, h5⟩
      · rintro (rfl | h4)
        · exact empty_subset _
        · exact h4.1
    rw [h3, sum_insert (fun h4 => by simpa using (mem_filter.1 h4).2), prod_empty] at h2
    have h4 : ∏ Y ∈ 𝒯, (1 + g Y) ≤ Real.exp (∑ Y ∈ 𝒯, g Y) := by
      rw [Real.exp_sum]
      refine prod_le_prod (fun Y _ => by linarith [hg0 Y]) fun Y _ => ?_
      rw [add_comm]; exact Real.add_one_le_exp _
    have h5 := Real.abs_exp_sub_one_le (x := ∑ Y ∈ 𝒯, g Y)
      (by rw [abs_of_nonneg hS1]; exact hS0.trans hDβ)
    rw [abs_of_nonneg hS1] at h5
    have h6 := (abs_le.1 h5).2
    linarith
  have hw0 : 0 ≤ gw γ Z₀ * 2 ^ 8 := mul_nonneg (gw_nonneg hγ _) (by norm_num)
  calc _ = ∑ p ∈ S.sigma (families L Z₀), gw γ p.1 * (2 ^ Z₀.card * ∏ Y ∈ p.2, k Y) := by
        rw [sum_sigma]
        exact sum_congr rfl fun X _ => by rw [total, mul_sum]
    _ ≤ ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, gw γ Z₀ * 2 ^ 8 * ∏ Y ∈ 𝒜, g Y := by
        refine sum_le_of_injOn (fun p => p.2) (fun 𝒜 _ => mul_nonneg hw0 (prod_nonneg fun Y _ =>
          hg0 Y)) (fun p hp => ?_) (fun p hp p' hp' he => ?_) fun p hp => ?_
        · obtain ⟨h2, _, h3⟩ := inside (mem_sigma.1 hp).2 (hs _ (mem_sigma.mp hp).1)
          exact mem_filter.2 ⟨mem_powerset.2 fun Y hY => mem_filter.2 (h2 Y hY), h3⟩
        · obtain ⟨_, h2, _⟩ := inside (mem_sigma.1 hp).2 (hs _ (mem_sigma.mp hp).1)
          obtain ⟨_, h3, _⟩ := inside (mem_sigma.1 hp').2 (hs _ (mem_sigma.mp hp').1)
          obtain ⟨X, 𝒜⟩ := p
          obtain ⟨X', 𝒜'⟩ := p'
          simp only at he h2 h3
          subst he; subst h2; subst h3; rfl
        · obtain ⟨_, h2, _⟩ := inside (mem_sigma.1 hp).2 (hs _ (mem_sigma.mp hp).1)
          have h3 : gw γ p.1 ≤ gw γ Z₀ * ∏ Y ∈ p.2, gw γ Y := by
            rw [← h2]
            exact (gw_union_le hγ _ _).trans (mul_le_mul_of_nonneg_left
              (gw_supp_le (s := id) hγ p.2) (gw_nonneg hγ _))
          have h4 : (2 : ℝ) ^ Z₀.card ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) h8
          have h5 : 0 ≤ ∏ Y ∈ p.2, k Y := prod_nonneg fun Y _ => hk Y
          calc _ ≤ (gw γ Z₀ * ∏ Y ∈ p.2, gw γ Y) * (2 ^ 8 * ∏ Y ∈ p.2, k Y) :=
                mul_le_mul h3 (mul_le_mul_of_nonneg_right h4 h5) (mul_nonneg (by positivity) h5)
                  (mul_nonneg (gw_nonneg hγ _) (prod_nonneg fun Y _ => gw_nonneg hγ Y))
            _ = _ := by rw [prod_mul_distrib]; ring
    _ = gw γ Z₀ * 2 ^ 8 * ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, ∏ Y ∈ 𝒜, g Y := by rw [mul_sum]
    _ ≤ gw γ Z₀ * 2 ^ 8 * (432 * β) := mul_le_mul_of_nonneg_left h1 hw0
    _ = _ := by ring


lemma weight_gw (L : ℕ) (X : Finset Blk) :
    polymerWeight L 0 X = ENNReal.ofReal (gw (fun _ => (L:ℝ)^5) X) := by
  simp [polymerWeight,gw,pow_mul]

/-- A common estimate for the correction in both norms. -/
theorem cost (ho : Odd L) (hb : ∀ x ∈ B, x.lev = 0) (h8 : B.card ≤ 8)
    {n f : Finset Blk → ℝ≥0∞} (hs : ∀ Y, ¬ IsPoly L 0 Y → n Y = 0)
    (hβ : 0 ≤ β) (hsmall : 216 * β ≤ 1) (hn : polymerNorm L 0 0 n ≤ ENNReal.ofReal β)
    (hf : ∀ X, IsPoly L 0 X → f X ≤
      ∑ 𝒜 ∈ families L B X, (2:ℝ≥0∞)^B.card * ∏ Y ∈ 𝒜, n Y) :
    polymerNorm L 0 0 f ≤ polymerWeight L 0 B * ENNReal.ofReal (2^8 * (432 * β)) := by
  let γ := fun _ : Blk => (L:ℝ)^5
  have hγ (x) : 1 ≤ γ x := one_le_pow₀ (by exact_mod_cast ho.pos)
  let k (Y) := (n Y).toReal
  have hk (Y) : 0 ≤ k Y := ENNReal.toReal_nonneg
  have hfin (Y) : ENNReal.ofReal (k Y) = n Y := by
    apply ENNReal.ofReal_toReal
    by_cases hy : IsPoly L 0 Y
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_polymerNorm ho.pos le_rfl hy n).trans hn)
    · exact (hs Y hy).trans_ne ENNReal.zero_ne_top
  have hsum (Λ : Finset Blk) (x : Blk) :
      ∑ X ∈ Λ.powerset.filter (fun X => x ∈ X), gw γ X * k X ≤ β := by
    apply (ENNReal.ofReal_le_ofReal_iff hβ).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg (gw_nonneg hγ _) (hk X))]
    simp_rw [ENNReal.ofReal_mul (gw_nonneg hγ _),hfin]
    rw [← sum_filter_of_ne (p := IsPoly L 0) (fun Y _ hy => by
      by_contra h; exact hy (by rw [hs Y h,mul_zero]))]
    exact (sum_le_sum fun Y _ => (congrArg (· * n Y) (weight_gw L Y).symm).le).trans
      ((root_sum (y := x) n _ (fun Y hy => ⟨(mem_filter.mp hy).2,
        (mem_filter.mp (mem_filter.mp hy).1).2⟩)).trans hn)
  have ht (X) : 0 ≤ total L k B X :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) (prod_nonneg fun Y _ => hk Y)
  refine iSup_le fun x => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let A := S.image Subtype.val
  let Λ := B ∪ A.biUnion id
  have hA (X) (h : X ∈ A) : IsPoly L 0 X := by
    obtain ⟨Y,_,rfl⟩ := mem_image.mp h
    exact Y.property.1
  have hΛ (l) (h : l ∈ Λ) : l.lev = 0 := by
    rcases mem_union.mp h with h|h
    · exact hb _ h
    obtain ⟨X,hX,hl⟩ := mem_biUnion.mp h
    exact (hA X hX).2 _ hl
  have h := total_sum ho hΛ hγ hk hβ (hsum Λ) hsmall subset_union_left h8 A
    (fun X hX _ hl => mem_union_right _ (mem_biUnion.mpr ⟨X,hX,hl⟩))
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun X _ => mul_nonneg (gw_nonneg hγ _) (ht X)),
    ENNReal.ofReal_mul (gw_nonneg hγ B)] at he
  unfold A at he
  rw [sum_image (fun _ _ _ _ h => Subtype.ext h)] at he
  rw [weight_gw]
  refine le_trans (sum_le_sum fun Y _ => ?_) he
  rw [ENNReal.ofReal_mul (gw_nonneg hγ _),weight_gw]
  refine mul_le_mul_of_nonneg_left ((hf _ Y.property.1).trans_eq ?_) zero_le
  unfold total
  rw [ENNReal.ofReal_sum_of_nonneg (fun 𝒜 _ => mul_nonneg (by positivity)
    (prod_nonneg fun Y _ => hk Y))]
  refine sum_congr rfl fun 𝒜 _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_prod_of_nonneg (fun Y _ => hk Y)]
  simp_rw [hfin]

end
end ConformalPhi4.BMS.Unit
