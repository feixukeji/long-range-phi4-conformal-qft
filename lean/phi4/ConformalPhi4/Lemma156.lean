/-
**引理 15.6**：体的临界流的活动度，对任意大的基 `𝖬`，`sup_Δ ∑_{X ∋ Δ} 𝖬^{|X|} ‖K_k(X)‖_{h,G_κ} ≤ a`。
前提只有流的定义（`Bulk`、`IsFlow`）与附录 B 的估计（`Bulk.Est`）。
-/
import ConformalPhi4.EstAll
import ConformalPhi4.ConnStep

open Finset MeasureTheory ProbabilityTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling Step JetK Polymer Reblock Extraction Fld Cluster ConformalPhi4.Lattice

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] [MeasurableAdd₂ 𝔽]
  [MeasurableNeg 𝔽] {L : ℕ}

namespace Bulk

variable {F : Fld 𝔽 L} {B : Bulk F} {κ₀ cP R : ℝ} {i : ℕ}

lemma 𝔼_zero (N : Noise F i) : 𝔼 N 0 = 0 := by
  show ∫ _ω, (0 : ℝ) ∂N.P = 0
  exact integral_zero _ _

/-- 体的一步的几何。 -/
lemma sdB (hodd : Odd L) (hL : 180 ≤ L) (N : Noise F i) {A : Finset Blk} (hA : ∀ l ∈ A, l.lev = i + 1)
    (S : Finset N.C) : SD N (kids L A) ∅ (kids L A) (up (L := L)) S (Dg L) where
  um_sub := subset_rfl
  fz_u := disjoint_empty_left _
  um_lev := fun x hx => by have := hA _ ((mem_kids hodd hA).1 hx); simpa [up] using this
  q_um := fun _ _ => rfl
  q_off := fun _ h1 h2 => absurd h1 h2
  sep := fun _ h1 h2 => absurd h1 h2
  off := fun _ h1 h2 => absurd h1 h2
  full := fun l hl x _ hxl => by
    rw [image_kids hodd hA] at hl
    exact (mem_kids hodd hA).2 (hxl ▸ hl)
  fib := fun n hn => Nat.cast_le.1 ((geomB hodd hL hA).fib n hn)

lemma kids_one (hodd : Odd L) {i : ℕ} {l x : Blk} (hl : l.lev = i + 1) :
    x ∈ kids L {l} ↔ up (L := L) x = l := by
  rw [mem_kids hodd (i := i) (A := {l}) fun y hy => by rw [mem_singleton.1 hy, hl], mem_singleton]

lemma xdB (hodd : Odd L) {A : Finset Blk} (hA : ∀ l ∈ A, l.lev = i + 1) :
    XD (L := L) (kids L A) (kids L A) (up (L := L)) where
  um_sub := subset_rfl
  hq := fun _ _ => rfl
  q_off := fun _ h1 h2 => absurd h1 h2
  sep := fun _ h1 h2 => absurd h1 h2
  fibre := fun l hl => by
    rw [image_kids hodd hA] at hl
    ext x
    rw [mem_filter, mem_kids hodd hA, kids_one hodd (hA l hl)]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hl, h⟩⟩
  lev := ⟨i, fun l hl => by rw [image_kids hodd hA] at hl; exact hA l hl⟩
  hL := hodd.pos

/-- 含 `l` 的小集都用到时，边界修正为零。 -/
lemma P₃_zero {Λ Um : Finset Blk} {q : Blk → Blk} {Vo : Blk → 𝔽 → ℝ} (h : XD (L := L) Λ Um q)
    {l : Blk} (hl : l ∈ Um.image q) (hs : nb {l} ⊆ Um.image q) (φ : 𝔽) :
    P₃ q Λ (SmA L (Um.image q)) (vS Um B.Vt Vo φ) (B.fp φ)
      (B.vn (Um.image q) Vo φ) (B.cst (Um.image q)) l = 0 := by
  have h1 : (SmA L (Um.image q)).filter (fun W => l ∈ W) = sm L l := by
    rw [← h.filter_eq l]
    refine filter_eq_self.2 fun W hW => ?_
    obtain ⟨h2, h3, h4⟩ := mem_SmA.1 (mem_filter.1 hW).1
    exact mem_SmA.2 ⟨h2.trans hs, h3, h4⟩
  rw [P₃, cst_vn (h.lev1 hl) hl, newW, h1, h.vL_eq hl, Real.exp_add, Real.exp_sum]
  exact sub_self _

lemma nb_mono {Z Z' : Finset Blk} (h : Z ⊆ Z') : nb Z ⊆ nb Z' := by
  intro y hy
  obtain ⟨l, hl, h1⟩ := mem_biUnion.1 hy
  exact mem_biUnion.2 ⟨l, h hl, h1⟩

/-- 附录 B 的一步公式就是 `Knew`。 -/
lemma next_eq (hodd : Odd L) {K : Finset Blk → 𝔽 → ℝ} {Z : Finset Blk} (hZ : IsPoly L (i + 1) Z)
    (φ : 𝔽) : B.next i (nb Z) K Z φ =
      Knew (Tch L) (up (L := L)) (kids L (nb Z)) (SmA L ((kids L (nb Z)).image (up (L := L))))
        (𝔼 (B.N i)) (vS (kids L (nb Z)) B.Vt B.V φ)
        (KS (B.N i) ((kids L (nb Z)).biUnion (B.N i).nr) K φ)
        (PS (B.N i) ((kids L (nb Z)).biUnion (B.N i).nr) (kids L (nb Z)) B.V B.Vt φ) (B.fp φ) (B.fm φ)
        (B.vn ((kids L (nb Z)).image (up (L := L))) B.V φ)
        (B.cst ((kids L (nb Z)).image (up (L := L)))) Z := by
  have hA : ∀ l ∈ nb Z, l.lev = i + 1 := nb_lev hZ.2
  have hi := image_kids hodd hA
  rw [Knew_noBdry hZ.1.1 (by rw [hi]; exact self_nb Z) fun l hl => ?_]
  · rw [next, hi]
    congr 2
    refine prod_congr rfl fun l hl => ?_
    rw [cst, if_pos (self_nb Z hl)]
  · refine P₃_zero (xdB hodd hA) (by rw [hi]; exact self_nb Z hl) ?_ φ
    rw [hi]; exact nb_mono (singleton_subset_iff.2 hl)

lemma lev_unique {i j : ℕ} {X : Finset Blk} (hne : X.Nonempty) (hX : ∀ x ∈ X, x.lev = i)
    (h : IsPoly L j X) : j = i := by
  obtain ⟨x, hx⟩ := hne; rw [← hX x hx, h.2 x hx]

lemma K_nonpoly (hB : B.IsFlow) {X : Finset Blk} (hne : X.Nonempty) (hX : ∀ x ∈ X, x.lev = i)
    (h : ¬ IsPoly L i X) : B.K X = 0 :=
  hB.zero X fun ⟨j, _, hj⟩ => h (lev_unique hne hX hj ▸ hj)

/-- 体的活动度的范数不超过数值界 `kb`。 -/
theorem K_bd (hodd : Odd L) (hL : 180 ≤ L) (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hκ : 0 ≤ κ₀)
    (hcP : 0 ≤ cP) (hR : 2 < R) :
    ∀ (i : ℕ) (X : Finset Blk), X.Nonempty → (∀ x ∈ X, x.lev = i) →
      F.Bd X (B.K X) (kb L κ₀ (2 ^ Dg L) cP (ρR R) i X) := by
  have hρ : 0 ≤ ρR R := by
    have : 0 < R - 1 := by linarith
    unfold ρR; positivity
  have h2 : (0 : ℝ) ≤ 2 ^ Dg L := pow_nonneg (by norm_num) _
  intro i
  induction i with
  | zero =>
    intro X hne hX
    have h1 : B.K X = 0 := hB.zero X fun ⟨j, hj, hjX⟩ => by
      have := lev_unique hne hX hjX; omega
    rw [h1]; exact (normSys F).zero X
  | succ i ih =>
    intro Z hne hZ
    by_cases hP : IsPoly L (i + 1) Z
    swap
    · rw [K_nonpoly hB hne hZ hP, kb_zero hP]; exact (normSys F).zero Z
    by_cases h8 : Z.card ≤ 8
    · rw [kb, if_pos hP, if_pos h8]; exact hE.K_small _ Z hP h8
    have hA : ∀ l ∈ nb Z, l.lev = i + 1 := nb_lev hZ
    have hi := image_kids hodd hA
    have hlev : ∀ X ∈ polys (kids L (nb Z)), X.Nonempty ∧ ∀ x ∈ X, x.lev = i := fun X hX => by
      obtain ⟨h3, h4⟩ := mem_polys.1 hX
      exact ⟨h4, fun x hx => (sdB hodd hL (B.N i) hA ∅).um_lev x (h3 hx)⟩
    have hest := est hE (sdB hodd hL (B.N i) hA ((kids L (nb Z)).biUnion (B.N i).nr))
      (xdB hodd hA) (Vo := B.V) hcP hR (K := B.K) (k := kb L κ₀ (2 ^ Dg L) cP (ρR R) i)
      (fun X hX => ih X (hlev X hX).1 (hlev X hX).2) (kb_nonneg hκ h2 hcP hρ i)
    have h5 := bd_Knew (normSys F) (tch_refl hodd.pos) hest h2 hcP hρ (kb_nonneg hκ h2 hcP hρ i)
      (Z := Z) (by rw [hi]; exact self_nb Z) (𝔼_zero _)
    rw [kb, if_pos hP, if_neg h8, hB.succ i Z hP]
    have h6 : B.next i (nb Z) B.K Z = _ := funext fun φ => next_eq (B := B) hodd (K := B.K) hP φ
    rw [h6, hi] at *
    exact h5

/-- **引理 15.6。** -/
theorem lemma_15_6 (hodd : Odd L) (hL : 180 ≤ L) (hB : B.IsFlow) (hE : B.Est κ₀ cP R) (hR : 2 < R)
    {M a : ℝ} (hs : Small156 L κ₀ (2 ^ Dg L) cP (ρR R) M a) :
    ∃ κ : Finset Blk → ℝ, (∀ X, 0 ≤ κ X) ∧
      (∀ i X, X.Nonempty → (∀ x ∈ X, x.lev = i) → F.Bd X (B.K X) (κ X)) ∧
      ∀ (i : ℕ) (A : Finset Blk), (∀ l ∈ A, l.lev = i) → ∀ x : Blk,
        ∑ X ∈ A.powerset.filter (fun X => x ∈ X), M ^ X.card * κ X ≤ a := by
  have hK := K_bd hodd hL hB hE hs.κ_nonneg hs.p_nonneg hR
  have h2 : (0 : ℝ) ≤ 2 ^ Dg L := pow_nonneg (by norm_num) _
  refine ⟨fun X => if h : X.Nonempty then kb L κ₀ (2 ^ Dg L) cP (ρR R) h.choose.lev X else 0,
    fun X => ?_, fun i X hne hX => ?_, fun i A hA x => ?_⟩
  · simp only; split_ifs
    · exact kb_nonneg hs.κ_nonneg h2 hs.p_nonneg hs.ρ_nonneg _ _
    · exact le_rfl
  · simp only [dif_pos hne]
    rw [hX _ hne.choose_spec]; exact hK i X hne hX
  · refine le_trans (le_of_eq (sum_congr rfl fun X hX => ?_)) (kb_sum hodd hL hs i A hA x)
    obtain ⟨h3, h4⟩ := mem_filter.1 hX
    have hne : X.Nonempty := ⟨x, h4⟩
    simp only [dif_pos hne]
    rw [hA _ (mem_powerset.1 h3 hne.choose_spec)]

end Bulk

end

end Flow

end ConformalPhi4
