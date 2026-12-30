import ConformalPhi4.UV.Marked.Unit

/-! InsUnit.corr_sum 对任意大小锚区的版本。保留指数，不作
小参数线性化，所以无需按锚区大小缩小 ε 的范围。 -/
open MeasureTheory Filter Topology
namespace ConformalPhi4.Flow.FC.UV.Marked
noncomputable section
open Tiling ConformalPhi4.Lattice Reveal Reveal.Alg CD Cpt Cluster BMS Limit DCutoff
open Finset Ins Polymer Extraction Fld ActBound Classical
attribute [local irreducible] Dg
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {L : ℕ} {Om : ℕ → Finset Pos} {i : ℕ} {k : Finset Blk → ℝ}

theorem attachments (h : Levels L Om) {γ : Blk → ℝ} (hγ : ∀ x, 1 ≤ γ x) (hk : ∀ X, 0 ≤ k X) {β : ℝ}
    (hβ : 0 ≤ β) (hsum : ∀ x, ∑ X ∈ (tl L Om i).powerset.filter (fun X => x ∈ X), gw γ X * k X ≤ β)
    {Z₀ : Finset Blk} (hZ : Z₀ ⊆ tl L Om i)
    (S : Finset (Finset Blk)) :
    ∑ X ∈ S, gw γ X * cn L Om i k Z₀ X ≤ gw γ Z₀ * 8 ^ Z₀.card * Real.exp (Z₀.card * (2 * Dg L * β)) := by
  set 𝒯 := (polys (tl L Om i)).filter fun Y => ¬ Apart (Tch L) Z₀ Y with h𝒯
  set g : Finset Blk → ℝ := fun Y => gw γ Y * k Y with hg
  have hg0 : ∀ Y, 0 ≤ g Y := fun Y => mul_nonneg (gw_nonneg hγ Y) (hk Y)
  have hS0 : ∑ Y ∈ 𝒯, g Y ≤ Z₀.card * (2 * Dg L * β) := by
    have h1 : 𝒯 ⊆ Z₀.biUnion fun z => ((tl L Om i).filter (Tch L z)).biUnion fun x =>
        (tl L Om i).powerset.filter fun X => x ∈ X := by
      intro Y hY
      obtain ⟨h2, h3⟩ := mem_filter.1 hY
      unfold Apart at h3
      push Not at h3
      obtain ⟨z, hz, x, hx, hzx⟩ := h3
      have h4 := (mem_polys.1 h2).1
      exact mem_biUnion.2 ⟨z, hz, mem_biUnion.2 ⟨x, mem_filter.2 ⟨h4 hx, hzx⟩,
        mem_filter.2 ⟨mem_powerset.2 h4, hx⟩⟩⟩
    have h2 : ∀ z ∈ Z₀, ∑ Y ∈ ((tl L Om i).filter (Tch L z)).biUnion
        (fun x => (tl L Om i).powerset.filter fun X => x ∈ X), g Y ≤ 2 * Dg L * β := by
      intro z hz
      refine (sum_biUnion_le' hg0 _ _).trans ((sum_le_sum fun x _ => hsum x).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hβ
      have h3 := deg_tl h i (hZ hz)
      calc (((tl L Om i).filter (Tch L z)).card : ℝ) ≤ ((2 * Dg L : ℕ) : ℝ) := Nat.cast_le.2 h3
        _ = _ := by push_cast; ring
    calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg h1 fun Y _ _ => hg0 Y
      _ ≤ ∑ z ∈ Z₀, 2 * Dg L * β := (sum_biUnion_le' hg0 _ _).trans (sum_le_sum h2)
      _ = Z₀.card * (2 * Dg L * β) := by rw [sum_const, nsmul_eq_mul]

  have h1 : ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, ∏ Y ∈ 𝒜, g Y ≤
      Real.exp (Z₀.card * (2 * Dg L * β)) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      prod_nonneg fun Y _ => hg0 Y).trans ?_
    rw [← prod_one_add]
    refine le_trans ?_ (Real.exp_le_exp.mpr hS0)
    rw [Real.exp_sum]
    refine prod_le_prod (fun Y _ => by linarith [hg0 Y]) fun Y _ => ?_
    rw [add_comm]; exact Real.add_one_le_exp _
  have hw0 : 0 ≤ gw γ Z₀ * 8 ^ Z₀.card := mul_nonneg (gw_nonneg hγ _) (by positivity)
  calc _ = ∑ p ∈ S.sigma (cf L Om i Z₀), gw γ p.1 * (8 ^ Z₀.card * ∏ Y ∈ p.2, k Y) := by
        rw [sum_sigma]
        exact sum_congr rfl fun X _ => by rw [cn, mul_sum]
    _ ≤ ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, gw γ Z₀ * 8 ^ Z₀.card * ∏ Y ∈ 𝒜, g Y := by
        refine sum_le_of_injOn (fun p => p.2) (fun 𝒜 _ => mul_nonneg hw0 (prod_nonneg fun Y _ =>
          hg0 Y)) (fun p hp => ?_) (fun p hp p' hp' he => ?_) fun p hp => ?_
        · obtain ⟨h2, _, h3⟩ := cf_mem (mem_sigma.1 hp).2
          exact mem_filter.2 ⟨mem_powerset.2 fun Y hY => mem_filter.2 (h2 Y hY), h3⟩
        · obtain ⟨_, h2, _⟩ := cf_mem (mem_sigma.1 hp).2
          obtain ⟨_, h3, _⟩ := cf_mem (mem_sigma.1 hp').2
          obtain ⟨X, 𝒜⟩ := p
          obtain ⟨X', 𝒜'⟩ := p'
          simp only at he h2 h3
          subst he; subst h2; subst h3; rfl
        · obtain ⟨_, h2, _⟩ := cf_mem (mem_sigma.1 hp).2
          have h3 : gw γ p.1 ≤ gw γ Z₀ * ∏ Y ∈ p.2, gw γ Y := by
            rw [← h2]
            exact (gw_union_le hγ _ _).trans (mul_le_mul_of_nonneg_left
              (gw_supp_le (s := id) hγ p.2) (gw_nonneg hγ _))
          have h4 : (8 : ℝ) ^ Z₀.card ≤ 8 ^ Z₀.card := le_rfl
          have h5 : 0 ≤ ∏ Y ∈ p.2, k Y := prod_nonneg fun Y _ => hk Y
          calc _ ≤ (gw γ Z₀ * ∏ Y ∈ p.2, gw γ Y) * (8 ^ Z₀.card * ∏ Y ∈ p.2, k Y) :=
                mul_le_mul h3 (mul_le_mul_of_nonneg_right h4 h5) (mul_nonneg (by positivity) h5)
                  (mul_nonneg (gw_nonneg hγ _) (prod_nonneg fun Y _ => gw_nonneg hγ Y))
            _ = _ := by rw [prod_mul_distrib]; ring
    _ = gw γ Z₀ * 8 ^ Z₀.card * ∑ 𝒜 ∈ 𝒯.powerset.filter Finset.Nonempty, ∏ Y ∈ 𝒜, g Y := by rw [mul_sum]
    _ ≤ gw γ Z₀ * 8 ^ Z₀.card * Real.exp (Z₀.card * (2 * Dg L * β)) := mul_le_mul_of_nonneg_left h1 hw0

variable {s : SD} (v : VB s) {Z : Finset Blk} {Ω : ℕ → Finset Pos}

def unitPrice (v : VB s) (m : ℕ) :=
  (v.M₁^2)^m * 8^m * (1 + Real.exp (m * (2 * Dg s.L * v.β)))

def costs (v : VB s) (Ω : ℕ → Finset Pos) (i : ℕ) :=
  ks s.L Ω v.κ₀ (2^Dg s.L) v.cP (Bulk.ρR v.R) i

def bill (v : VB s) (Ω : ℕ → Finset Pos) (i : ℕ) (Z X : Finset Blk) :=
  (if X = Z then (8:ℝ)^Z.card else 0) + cn s.L Ω i (costs v Ω i) Z X

lemma costs_nn (Ω : ℕ → Finset Pos) (i : ℕ) : ∀ X, 0 ≤ costs v Ω i X :=
  ks_nonneg v.sm.s156.κ_nonneg (zero_le_one.trans v.sm.C_ge) v.sm.s156.p_nonneg
    v.sm.s156.ρ_nonneg i

lemma bill_nn (Ω : ℕ → Finset Pos) (i : ℕ) (Z X : Finset Blk) : 0 ≤ bill v Ω i Z X :=
  add_nonneg (by split_ifs <;> positivity) (cn_nonneg (costs_nn v Ω i) Z X)

lemma bill_bound (h : Levels s.L Ω) (hn : 1 ≤ i) (ha : Z ⊆ act Ω i) (X : Finset Blk) :
    (fld v.P s.L s.odd).Bd X (v.B.unitF Ω v.B.V i Z X) (bill v Ω i Z X) := by
  let F := fld v.P s.L s.odd
  have hz : ∀ l ∈ Z, 1 ≤ l.lev := fun _ hl => hn.trans (mem_act.mp (ha hl)).1.ge
  rw [funext (Bulk.unitF_split (B := v.B) (Om := Ω) (V0 := v.B.V) i Z X),bill]
  refine (normSys F).add ?_ (Bulk.corrF_bd (V0 := v.B.V) v.est v.R2 h
    (costs_nn v Ω i) (Bulk.Kv_bd v.fl v.est v.sm.s156.κ_nonneg v.sm.s156.p_nonneg v.R2 h i) hz X)
  by_cases hx : X = Z
  swap
  · simp only [if_neg hx]; exact (normSys F).zero X
  subst X
  simp only [if_true]
  suffices ∀ S ⊆ Z, F.Bd S (fun φ => ∏ l ∈ S, Real.exp (-v.B.Vv v.B.V l φ)) (8^S.card) from
    this _ subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp only [prod_empty,card_empty,pow_zero]; exact (normSys F).one
  | insert a S ha' ih =>
    intro hS
    have ht := hz a (hS (mem_insert_self _ _))
    have hu : (fun φ => Real.exp (-v.B.Vv v.B.V a φ)) = fun φ => Real.exp (-v.B.V a φ) := by
      funext φ; simp [Bulk.Vv]
    have hh := (normSys F).mul (disjoint_singleton_left.mpr ha')
      (hu ▸ Bulk.expV_bd v.est v.R2 ht) (ih ((subset_insert _ _).trans hS))
    rw [← insert_eq] at hh
    simp only [prod_insert ha',card_insert_of_notMem ha',pow_succ']
    exact hh

lemma bill_sum (h : Levels s.L Ω) (hβ : 0 ≤ v.β) (ha : Z ⊆ act Ω i)
    (S : Finset (Finset Blk)) :
    ∑ X ∈ S, gw (γl Ω v.M₁ i) X * bill v Ω i Z X ≤ unitPrice v Z.card := by
  let γ := γl Ω v.M₁ i
  have hh : Z ⊆ tl s.L Ω i := fun _ hx => mem_tl.mpr (Or.inr (ha hx))
  have hu := attachments h (one_le_γl v.sm.M1 i) (costs_nn v Ω i) hβ
    (ks_sum h v.sm hβ i) hh S
  have he : gw γ Z = (v.M₁^2)^Z.card := gw_const fun x hx => by unfold γ; rw [γl,if_pos (ha hx)]
  have hd : ∑ X ∈ S, gw γ X * (if X = Z then (8:ℝ)^Z.card else 0) ≤ gw γ Z * 8^Z.card := by
    by_cases hz : Z ∈ S
    · rw [sum_eq_single_of_mem Z hz (fun _ _ hn => by rw [if_neg hn,mul_zero]),if_pos rfl]
    rw [sum_eq_zero fun X hx => by rw [if_neg (show X ≠ Z by rintro rfl; contradiction),mul_zero]]
    exact mul_nonneg (gw_nonneg (one_le_γl v.sm.M1 _) _) (by positivity)
  simp only [bill,mul_add,sum_add_distrib]
  refine (add_le_add hd hu).trans_eq ?_
  rw [unitPrice,← he,mul_add,mul_one]

end
end ConformalPhi4.Flow.FC.UV.Marked
