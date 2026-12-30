/-
揭示结束时的条件配分函数 `Zm`，写成命题 15.5 的 `Zi`。
-/
import ConformalPhi4.ZmZi
import ConformalPhi4.RevealAlg

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

namespace FC

open Reveal Tiling ConformalPhi4.Lattice Reveal.Alg

open Classical in
section

variable {D : CD} {P : CPar} {L : ℕ}

lemma Zg_congr {S S' : ℕ → Finset Pos} {G : Sm → ℝ} : ∀ {i : ℕ} (_ : ∀ j < i, S j = S' j) (φ : Sm), Zg D L S G i φ = Zg D L S' G i φ
  | 0, _, _ => rfl
  | i + 1, h, φ => by
    simp only [Zg]
    rw [h i (Nat.lt_succ_self i)]
    exact integral_congr_ae (ae_of_all _ fun u => Zg_congr (fun j hj => h j (by omega)) _)

lemma mem_filter' {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α} : a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

lemma mem_biUnion' {α β : Type*} {inst : DecidableEq β} {s : Finset α} {t : α → Finset β} {b : β} : b ∈ @Finset.biUnion α β inst s t ↔ ∃ a ∈ s, b ∈ t a := Finset.mem_biUnion

/-- 具体的涨落场下未揭示的胞腔。 -/
lemma mem_cells {hL : Odd L} {h180 : 180 ≤ L} (B : Bulk (fld P L hL)) (hN : B.N = Nz D P hL h180) (Om : ℕ → Finset Pos) (i : ℕ) :
    ∃ S : Finset Pos, (∀ a, a ∈ S ↔ ∀ b : Pos, (∀ k, |b k - a k| ≤ (L / 4 + 4 : ℕ)) → b ∈ Om i ∧ par L b ∈ Om (i + 1)) ∧
      ∀ (Zt : Sm → ℝ) (φ : Sm), ∫ u, Zt ((B.N i).fs (B.cells Om i) u + φ) ∂(B.N i).P =
        ∫ u, Zt (∑ a ∈ S, D.Ic L ⟨i, a⟩ (u a) + φ) ∂(Measure.infinitePi fun _ : Pos => stdγ ℕ) := by
  obtain ⟨N, V, Vt, F0, F1, K, n1, n2, n3, fl⟩ := B
  simp only at hN
  subst hN
  refine ⟨Bulk.cells (B := ⟨Nz D P hL h180, V, Vt, F0, F1, K, n1, n2, n3, fl⟩) Om i, fun a => ?_, fun Zt φ => rfl⟩
  have h1 : a ∈ Bulk.cells (B := ⟨Nz D P hL h180, V, Vt, F0, F1, K, n1, n2, n3, fl⟩) Om i ↔ bsn L i a ⊆ mg L Om i := by
    refine mem_filter'.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h2 : (⟨i, a⟩ : Blk) ∈ bsn L i a := mem_bsn.2 ⟨rfl, fun k => by rw [sub_self, abs_zero]; positivity⟩
    exact mem_biUnion'.2 ⟨⟨i, a⟩, h h2, ((Nz D P hL h180 i).mem_nr _ _).2 h2⟩
  refine h1.trans ?_
  constructor
  · intro h b hb
    have h3 := h (mem_bsn.2 ⟨rfl, hb⟩ : (⟨i, b⟩ : Blk) ∈ bsn L i a)
    exact ⟨(mem_mg.1 h3).2.1, (mem_mg.1 h3).2.2⟩
  · intro h x hx
    obtain ⟨h3, h4⟩ := mem_bsn.1 hx
    obtain ⟨h5, h6⟩ := h x.pos h4
    exact mem_mg.2 ⟨h3, h5, h6⟩

/-- `Zi`、`ZO` 都是逐层积分。 -/
theorem Zi_Zg {hL : Odd L} {h180 : 180 ≤ L} (B : Bulk (fld P L hL)) (hN : B.N = Nz D P hL h180) (Om : ℕ → Finset Pos) (V0 : Blk → Sm → ℝ) (𝒪 : Sm → ℝ) :
    ∃ S : ℕ → Finset Pos, (∀ i a, a ∈ S i ↔ ∀ b : Pos, (∀ k, |b k - a k| ≤ (L / 4 + 4 : ℕ)) → b ∈ Om i ∧ par L b ∈ Om (i + 1)) ∧
      (∀ i φ, B.Zi Om V0 i φ = Zg D L S (fun φ => ∏ x ∈ act Om 0, Real.exp (-V0 x φ)) i φ) ∧
      ∀ i φ, B.ZO Om V0 𝒪 i φ = Zg D L S (fun φ => 𝒪 φ * ∏ x ∈ act Om 0, Real.exp (-V0 x φ)) i φ := by
  choose S h1 h2 using mem_cells B hN Om
  refine ⟨S, h1, fun i => ?_, fun i => ?_⟩
  · induction i with
    | zero => exact fun φ => rfl
    | succ i ih =>
      intro φ
      rw [Bulk.Zi, h2 i, Zg]
      exact integral_congr_ae (ae_of_all _ fun u => ih _)
  · induction i with
    | zero => exact fun φ => rfl
    | succ i ih =>
      intro φ
      rw [Bulk.ZO, h2 i, Zg]
      exact integral_congr_ae (ae_of_all _ fun u => ih _)

/-- **条件配分函数。** `E` 恰是外露的胞腔。 -/
theorem lm_Zg (A : Alg) (hr : A.r = A.L / 4 + 3) {Om : ℕ → Finset Pos} (hlev : Levels A.L Om) {E : Finset A.C} (hE : ∀ c : A.C, c ∈ E ↔ A.Ex Om c.1)
    (hJ : ∀ j, A.J < j → Om j = ∅) (hcl : ∀ i a, i < A.J → ¬ A.Ex Om ⟨i, a⟩ → (⟨i, a⟩ : Blk) ∈ A.Cl)
    {S : ℕ → Finset Pos} (hS : ∀ i a, a ∈ S i ↔ ∀ b : Pos, (∀ k, |b k - a k| ≤ (A.L / 4 + 4 : ℕ)) → b ∈ Om i ∧ par A.L b ∈ Om (i + 1))
    {G : Sm → ℝ} (hG : Measurable G) (hG0 : ∀ φ, 0 ≤ G φ) {M : ℝ} (hM : ∀ φ, |G φ| ≤ M) (b : Sm) (σ : A.C → Yc) :
    (∫⋯∫⁻_Eᶜ, (fun τ => ENNReal.ofReal (G (b + ∑ c : A.C, D.Ic A.L c.1 (τ c).1))) ∂fun _ => γY) σ =
      ENNReal.ofReal (Zg D A.L S G A.J (b + ∑ c ∈ E, D.Ic A.L c.1 (σ c).1)) := by
  have hL1 : (0 : ℤ) < A.L := by exact_mod_cast A.odd.pos
  have hex : ∀ i a, ¬ A.Ex Om ⟨i, a⟩ ↔ ∀ b : Pos, (∀ k, |b k - a k| ≤ (A.L / 4 + 4 : ℕ)) → par A.L b ∈ Om (i + 1) := fun i a => by
    unfold Alg.Ex
    push Not
    have e : ((A.r : ℕ) : ℤ) + 1 = ((A.L / 4 + 4 : ℕ) : ℤ) := by rw [hr]; push_cast; ring
    rw [e]
  have htop : ∀ c : A.C, c ∉ E → c.1.lev < A.J := fun c hc => by
    by_contra h
    have h1 := (hex c.1.lev c.1.pos).1 fun h2 => hc ((hE c).2 h2)
    have h2 := h1 c.1.pos fun k => by rw [sub_self, abs_zero]; positivity
    rw [hJ _ (by omega)] at h2; exact Finset.notMem_empty _ h2
  have hlow : low (fun c : A.C => c.1) Eᶜ A.J = Eᶜ := Finset.filter_true_of_mem fun c hc => htop c (Finset.mem_compl.1 hc)
  have h1 := multi D (L := A.L) (fun c : A.C => c.1) Eᶜ Subtype.val_injective hG hG0 hM b A.J σ
  rw [hlow, compl_compl] at h1
  rw [h1]
  congr 1
  refine Zg_congr (fun i hi => ?_) _
  ext a
  rw [hS, Sl, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hc
    have h4 : ¬ A.Ex Om ⟨i, c.1.pos⟩ := fun h => Finset.mem_compl.1 h2 ((hE c).2 (by rwa [show c.1 = ⟨i, c.1.pos⟩ from Blk.ext h3 rfl]))
    intro b hb
    have h5 := (hex i c.1.pos).1 h4 b hb
    refine ⟨hlev.nest i _ h5 b fun k => ?_, h5⟩
    have h6 := par_bound hlev.odd (b k)
    show |b k - A.L * ((b k + (A.L : ℤ) / 2) / A.L)| ≤ _
    have := abs_nonneg (b k - A.L * ((b k + (A.L : ℤ) / 2) / A.L))
    linarith
  · intro h
    have h4 : ¬ A.Ex Om ⟨i, a⟩ := (hex i a).2 fun b hb => (h b hb).2
    exact ⟨⟨⟨i, a⟩, hcl i a hi h4⟩, Finset.mem_filter.2 ⟨Finset.mem_compl.2 fun h5 => h4 ((hE _).1 h5), rfl⟩, rfl⟩

end

end FC

end Flow

end ConformalPhi4
