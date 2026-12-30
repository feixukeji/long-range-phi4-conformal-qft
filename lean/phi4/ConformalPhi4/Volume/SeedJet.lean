import ConformalPhi4.Volume.JoinCap

/-! Uniform periodic jets for the unit and contact representatives. -/
open Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Flow.FC.DCutoff Tiling BMS Cluster Polymer Extraction Ins Classical

variable {a : ℕ} [NeZero a] {B X : Finset (Site a)} {k : Pol a ℝ} {β b : ℝ}
  {K u : Activities a} {v : Site a → Sm → ℂ} {h κ : ℝ}
open JetN
local instance (priority := high) seedJetEq (n : ℕ) : DecidableEq (Site n) := Classical.typeDecidableEq _

omit [NeZero a] in
lemma seed_mul {Y : Finset (Site a)} {F G : Sm → ℂ}
    (hf : JetBd h κ X F b) (hg : JetBd h κ Y G β) (hd : Disjoint X Y) :
    JetBd h κ (X ∪ Y) (fun φ => F φ * G φ) (b*β) := by
  convert! hf.mul hg hd using 2; congr!

def UnitLine (h : ℝ) (v : Site a → Sm → ℂ) :=
  ∀ i, ∀ φ ∈ periodicSet a, ∀ f, Direction h {i} f →
    ContDiff ℝ 9 (along (v i) φ f) ∧ Jn 9 (along (v i) φ f) 0 ≤ 2

omit [NeZero a] in
lemma free_jet (hv : UnitLine h v) (hk : 0 ≤ κ) (X : Finset (Site a)) :
    JetBd h κ X (fun φ => ∏ i ∈ X, v i φ) (2^X.card) := by
  intro φ hp f hf
  have H (i) (hi : i ∈ X) := hv i φ hp f (hf.subset (singleton_subset_iff.mpr hi))
  have hd (i) (hi : i ∈ X) := (H i hi).1
  refine ⟨contDiff_prod hd,(Jn_prod_le _ hd 0).trans ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod (fun i _ => siteG_one hk φ i)))
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun i hi => (H i hi).2)

omit [NeZero a] in
lemma unit_jet (hv : UnitLine h v) (hp : 0 ≤ κ) (hn : ∀ Y, 0 ≤ k Y)
    (hk : ∀ Y, JetBd h κ Y (K Y) (k Y)) (B X : Finset (Site a)) :
    JetBd h κ X (fun φ => unitA Adj X (fun i => v i φ) (fun Y => K Y φ) B X)
      (unitCap k B X) := by
  unfold unitCap unitA
  apply JetBd.sum
  intro C hC
  obtain ⟨hF,he⟩ := mem_filter.mp hC
  have ht := JetBd.prod C (mem_fams.mp (fat_info hF).1).2.2 (fun Y _ => hk Y)
  have hm := seed_mul (free_jet hv hp (B \ U C)) ht (disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2))
  erw [show B \ U C ∪ U C = B ∪ U C by ext; simp,he] at hm
  exact hm.mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_le_card sdiff_subset))
    (prod_nonneg fun Y _ => hn Y))

omit [NeZero a] in
lemma fill_jet (hv : UnitLine h v) (hp : 0 ≤ κ) (hn : ∀ Y, 0 ≤ k Y)
    (hk : ∀ Y, JetBd h κ Y (K Y) (k Y)) (B Y X : Finset (Site a)) :
    JetBd h κ (X \ Y) (fun φ => fill Adj B (fun i => v i φ) (fun Z => K Z φ) Y X)
      (unitCap k (B \ Y) (X \ Y)) := by
  refine unit_jet hv hp hn (K := fun Z φ => outside Adj Y (fun W => K W φ) Z) ?_ _ _
  intro Z
  by_cases hZ : Apart Adj Y Z
  · simp only [outside,if_pos hZ]; exact hk Z
  simp only [outside,if_neg hZ]
  exact (JetBd.zero h κ Z).mono (hn Z)

omit [NeZero a] in
lemma join_jet (hv : UnitLine h v) (hp : 0 ≤ κ) (hn : ∀ Y, 0 ≤ k Y)
    (hk : ∀ Y, JetBd h κ Y (K Y) (k Y)) {w : Pol a ℝ} (hw : ∀ Y, 0 ≤ w Y)
    (hu : ∀ Y, JetBd h κ Y (u Y) (w Y)) {x : Site a} (hx : At x u) (B X : Finset (Site a)) :
    JetBd h κ X (fun φ => joinAt Adj B (fun i => v i φ) (fun Y => K Y φ) (fun Y => u Y φ) X)
      (joinCap k w x B X) := by
  unfold joinCap joinAt
  rw [sum_filter]
  apply JetBd.sum
  intro Y hy
  by_cases hY : x ∈ Y
  · rw [if_pos hY]
    have hu' : JetBd h κ Y (fun φ => if Apart Adj Y B then 0 else u Y φ) (w Y) := by
      by_cases hA : Apart Adj Y B
      · simp only [if_pos hA]; exact (JetBd.zero h κ Y).mono (hw _)
      simp only [if_neg hA]; exact hu Y
    have hm := seed_mul hu' (fill_jet hv hp hn hk B Y X) (disjoint_left.mpr (fun _ hi hY => (mem_sdiff.mp hY).2 hi))
    rw [union_sdiff_of_subset (mem_powerset.mp hy)] at hm
    exact hm
  simp only [if_neg hY,hx Y hY,Pi.zero_apply,ite_self,zero_mul]
  exact JetBd.zero h κ X

end
end ConformalPhi4.Volume
