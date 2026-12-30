import ConformalPhi4.Volume.ShortJets

/-! Use the stronger remainder estimate from three blocks onwards.
The order-two kernel has empty integration domain on these sets. -/
open Finset MeasureTheory
open scoped ENNReal
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff BMS Tiling JetN Cluster Classical

variable {a : ℕ} [NeZero a] {ρ : Mollifier R3} {N : NoiseBasis ρ} {P : Plan N}
  {D : DCutoff} {ε g m : ℝ} {A : D.Dynamics P ε} [NeZero P.L] {h κ : ℝ}
  {X : Finset (Site a)} {u : Sm → ℂ}

def jetCost (h κ : ℝ) (K : Activities a) : Pol a ℝ :=
  fun X => (hCost h κ X (K X)).toReal

omit [NeZero a] in
lemma JetBd.sharpen {b : ℝ} (hu : JetBd h κ X u b) :
    JetBd h κ X u (hCost h κ X u).toReal := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu.cost
  intro φ hp f hf
  refine ⟨(hu φ hp f hf).1,(div_le_iff₀ (reg_pos ..)).mp ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal ht).mp
    (le_iSup_of_le φ (le_iSup_of_le hp (le_iSup_of_le f (le_iSup_of_le hf le_rfl))))

omit [NeZero a] in
lemma cost_zero (X : Finset (Site a)) (h κ : ℝ) : hCost h κ X 0 = 0 :=
  nonpos_iff_eq_zero.mp (by simpa using (JetBd.zero h κ X).cost)

omit [NeZero a] in
lemma zero_cost_zero (X : Finset (Site a)) (h : ℝ) : zeroCost h X 0 = 0 :=
  nonpos_iff_eq_zero.mp ((zeroCost_le le_rfl X _ 0).trans_eq (cost_zero X h _))

omit [NeZero a] in
lemma jetCost_supported {K : Activities a} (hs : Supported K) (h κ : ℝ) :
    Supported (jetCost h κ K) := by
  intro X hx
  simp only [jetCost,hs _ hx,cost_zero,ENNReal.toReal_zero]

omit [NeZero P.L] in
lemma three_bulk (A : D.Dynamics P ε) (g m : ℝ) (n : ℕ)
    {Y : Finset Blk} (hy : 3 ≤ Y.card) :
    A.bulkInput g m n Y = (A.input g m n).R Y := by
  funext ψ
  simp [Dynamics.bulkInput,stepInputK,localQ,tX_empty hy]

def latticeBase (d : ℝ) := d^(-(1/14):ℝ)
def shortBudget (P : Plan N) (d : ℝ) :=
  (latticeBase d)^2 * (P.CL*d^(1/2:ℝ) + P.A*d^(3/4-ηB)) +
  (latticeBase d)^8 * (P.A*d^(3/4-ηB))

lemma latticeBase_one {d : ℝ} (hd : 0 < d) (h : d ≤ 1) : 1 ≤ latticeBase d :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd h (by norm_num)

omit [NeZero P.L] in
lemma remainder_short (hc : A.Critical g m) (n : ℕ) (b : Grid) :
    (∑ Y ∈ shortAt a b, ENNReal.ofReal ((P.L:ℝ)^(5*Y.card)) *
      fieldNorm A.S.rg.h P.κ ((A.input g m n).R (lifted 0 b Y))) ≤
      ENNReal.ofReal (P.A * (D.center P.L ε)^(3/4-ηB)) := by
  have h := lifted_pinned (a := a) P.odd.pos 0 0 b
    (fun Y => fieldNorm A.S.rg.h P.κ ((A.input g m n).R Y))
  simp only [zero_mul,Real.rpow_zero,one_mul] at h
  exact h.trans (hc.adm n).activity

lemma enn_root_to_real {ι : Type} (S : Finset ι) (w : ι → ℝ≥0∞) (f : ι → ℝ≥0∞)
    (hw : ∀ i, 1 ≤ w i) {b : ℝ} (hb : 0 ≤ b) (hs : (∑ i ∈ S, w i * f i) ≤ ENNReal.ofReal b) :
    (∑ i ∈ S, (f i).toReal) ≤ b := by
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact (sum_le_sum fun i _ => (ENNReal.ofReal_toReal_le).trans
    (le_mul_of_one_le_left zero_le (hw i))).trans hs

lemma short_spec {b : Grid} (hy : X ∈ shortAt a b) :
    Conn Adj X ∧ reduce a b ∈ X ∧ X.card < a := (mem_filter.mp hy).2

local instance (priority := high) smallJetEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

lemma short_restrict_sum (ha : 9 ≤ a) {k : Pol a ℝ} (hs : Supported k) (b : ℝ) (i : Site a) :
    rootSum b (shortPart k) i =
      ∑ Y ∈ (shortAt a (rep i)).filter (fun Y => Y.card ≤ 8), b^Y.card * k Y := by
  unfold rootSum shortAt
  simp only [sum_filter,shortPart,mul_ite,mul_zero,reduce_rep]
  refine sum_congr rfl fun Y _ => ?_
  by_cases hy : Conn Adj Y
  · by_cases hn : Y.card ≤ 8
    · simp [hy,hn,show Y.card < a by omega]
    simp [hn]
  simp [hy,hs _ hy]

theorem small_jets (ha : 29 ≤ a) (e : P.A*ε ≤ 1) (hc : A.Critical g m) (n : ℕ) :
    RootBound (latticeBase (D.center P.L ε))
      (shortPart (jetCost A.S.rg.h P.κ (torusK A g m n a))) (shortBudget P (D.center P.L ε)) := by
  let d := D.center P.L ε
  let b := latticeBase d
  let K := torusK A g m n a
  let k := jetCost A.S.rg.h P.κ K
  have hd : 0 < d := A.S.pos
  have hb : 1 ≤ b := latticeBase_one hd (A.S.range.2.trans e)
  have hb' := zero_le_one.trans hb
  have hn (X) : 0 ≤ k X := ENNReal.toReal_nonneg
  refine ⟨fun X => by unfold shortPart; split <;> [exact hn _;exact le_rfl],fun i => ?_⟩
  rw [short_restrict_sum (by omega) (jetCost_supported (torusK_supported A g m n) _ _)]
  let S := shortAt a (rep i)
  let w := fun X : Finset (Site a) => ENNReal.ofReal ((P.L:ℝ)^(5*X.card))
  let r := fun X : Finset (Site a) => fieldNorm A.S.rg.h P.κ ((A.input g m n).R (lifted 0 (rep i) X))
  have hw (X) : 1 ≤ w X := ENNReal.one_le_ofReal.mpr (one_le_pow₀ P.L1.le)
  have h₁ : (∑ Y ∈ S, k Y) ≤ P.CL*d^(1/2:ℝ) + P.A*d^(3/4-ηB) := by
    have hp := P.Cp
    have hq := P.Ap
    refine enn_root_to_real S w (fun Y => hCost A.S.rg.h P.κ Y (K Y)) hw (by positivity) ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (short_jets ha e hc n (rep i)).1
  have h₂ := enn_root_to_real S w r hw (b := P.A*d^(3/4-ηB)) (by have := P.Ap; have := A.S.pos; positivity)
    (remainder_short hc n (rep i))
  have ht (Y) (hy : Y ∈ S) (hl : 3 ≤ Y.card) : k Y ≤ (r Y).toReal := by
    obtain ⟨_,hi,hy'⟩ := short_spec hy
    have hx := (rooted_spec hi hy').1
    have hp := (hx.jet_cost (h_pos A) P.κ (u := K Y) (regular_bulk hc n)
      (fun _ hv => torusK_eq hc n ha hx hv)).1
    have hcard : 3 ≤ (Y.image (block 0 ∘ rooted (rep i) Y)).card :=
      hl.trans_eq (lifted_card hi hy' 0).symm
    rw [three_bulk A g m n hcard] at hp
    have hf : r Y ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_
        (remainder_short (a := a) hc n (rep i)))
      exact (le_mul_of_one_le_left zero_le (hw Y)).trans (single_le_sum (f := fun Z => w Z * r Z) (fun _ _ => zero_le) hy)
    exact ENNReal.toReal_mono hf hp
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hb' 2))
    (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hb' 8)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro Y hy
    obtain ⟨hy,hu⟩ := mem_filter.mp hy
    by_cases hv : Y.card ≤ 2
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hv) (hn Y))
        (mul_nonneg (pow_nonneg hb' _) ENNReal.toReal_nonneg)
    exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hb' _) (hn _))
      (mul_le_mul (pow_le_pow_right₀ hb hu) (ht _ hy (by omega)) (hn _) (pow_nonneg hb' _))
  exact fun _ _ _ => add_nonneg (mul_nonneg (pow_nonneg hb' _) (hn _))
    (mul_nonneg (pow_nonneg hb' _) ENNReal.toReal_nonneg)

end
end ConformalPhi4.Volume
