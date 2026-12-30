import ConformalQFT.TwistedMass

/-! Jet estimates for collecting a unit insertion on a fixed patch.
The nonempty part keeps one factor of the background activity. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Marks
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving JetN
open Volume (Activities Local At Carries reg along RootBound Supported Adj rep block project
  unitPrice unitCap Pol)
open Cluster Polymer Extraction Ins
open scoped SchwartzMap ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option Elab.async false
local instance (priority := high) unitEq (n : ℕ) : DecidableEq (Volume.Site n) := Classical.typeDecidableEq _
attribute [local irreducible] System.run meshPotential Mesh.sites Shell.covariance

variable {a L : ℕ} {h κ b c : ℝ} {X Y : Finset (Volume.Site a)} {u v : Sm → ℂ}
    {U : Activities a} {w : Pol a ℝ} {V : Volume.Site a → Sm → ℂ}

lemma disjoint_mul (hu : NineBound h κ X u b) (hv : NineBound h κ Y v c) (hd : Disjoint X Y) :
    NineBound h κ (X ∪ Y) (fun φ => u φ * v φ) (b*c) := by
  intro φ hp f hf
  obtain ⟨hd₁,h₁⟩ := hu φ hp f ⟨hf.1,fun _ hx => hf.2 _ (mem_union_left _ hx)⟩
  obtain ⟨hd₂,h₂⟩ := hv φ hp f ⟨hf.1,fun _ hx => hf.2 _ (mem_union_right _ hx)⟩
  refine ⟨hd₁.mul hd₂,(Jn_mul_le hd₁ hd₂ 0).trans ?_⟩
  rw [reg,prod_union hd,mul_mul_mul_comm b c]
  exact mul_le_mul h₁ h₂ (Jn_nonneg ..) ((Jn_nonneg ..).trans h₁)

lemma compatible_prod (A : Finset (Finset (Volume.Site a))) (hd : PW (Apart Adj) id A)
    (hu : ∀ X ∈ A, NineBound h κ X (U X) (w X)) :
    NineBound h κ (Polymer.U A) (fun φ => ∏ X ∈ A, U X φ) (∏ X ∈ A, w X) := by
  intro φ hp f hf
  have hr (X) (hx : X ∈ A) := hu X hx φ hp f
    ⟨hf.1,fun _ hi => hf.2 _ (mem_U.mpr ⟨X,hx,hi⟩)⟩
  have hs := fun X hx => (hr X hx).1
  refine ⟨contDiff_prod hs,(Jn_prod_le A hs 0).trans ?_⟩
  rw [Volume.reg_U hd,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun X hx => (hr X hx).2)

def Single (h : ℝ) (V : Volume.Site a → Sm → ℂ) :=
  ∀ i φ f, (∀ x : Volume.Grid, Volume.reduce a x = i → C2 x f ≤ h) →
    ContDiff ℝ 9 (along (V i) φ f) ∧ Jn 9 (along (V i) φ f) 0 ≤ 2

lemma site_jet {H : ℕ} (hH : Odd H) {A x : ℝ} (ha : 1 ≤ A) (hx : 0 < x)
    (hx' : x ≤ (stable_radius 9 A ha).choose_spec.2.choose)
    {g m : ℂ} (hg : x/2 ≤ g.re) (hg' : ‖g‖ ≤ 3*x) (hm : ‖m‖ ≤ x)
    (hb : |b| ≤ A) (hh : 0 < h) (h' : x*h^4 ≤ (stable_radius 9 A ha).choose^4) [NeZero a] :
    Single h (fun i φ => siteWeight a H g m b φ i) := by
  intro i φ f hf
  let l := block 0 (rep i)
  let R := restrictSmooth 6 (by decide) {l}
  let W := fun ψ : Patch {l} => Complex.exp (-meshPotential H ∅ g m b ψ)
  have hv : directionNorm 6 (by decide) {l} (R f) ≤ h := by
    refine directionNorm_restrict_le f hh.le ?_
    intro y hy
    rw [mem_singleton.mp hy]
    exact hf _ (Volume.reduce_rep i)
  have hd : ContDiff ℝ 9 W := (contDiff_infty.mp (potential_smooth hH (by decide) ∅ g m b) 9).neg.cexp
  have he : along (fun φ => siteWeight a H g m b φ i) φ f =
      fun t => W (R φ + t • R f) := by
    funext t
    rw [← map_smul,← map_add]; rfl
  rw [he]
  refine ⟨hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)),?_⟩
  have h₁ := (stable_radius 9 A ha).choose_spec.2.choose_spec.2
    (by decide : 4 ≤ 6) hH ∅ g m b x h hx hx' hg hg' hm hb hh h' (R φ)
  have h₂ := (diagonalJet_le_activityJet _ hh hd (R φ) (R f) hv (n := 9) le_rfl).trans h₁
  refine (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    (h₂.trans (ENNReal.ofReal_le_ofReal ?_))
  have ht : active H ∅ {l} ≤ 1 := (card_filter_le ..).trans_eq (card_singleton _)
  have hq : 0 ≤ quartic H ∅ (R φ) := by unfold quartic; positivity
  refine (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq))).trans ?_
  simpa only [pow_one] using pow_le_pow_right₀ (one_le_two (α := ℝ)) ht

lemma free (hv : Single h V) (hk : 0 ≤ κ) (X : Finset (Volume.Site a)) :
    NineBound h κ X (fun φ => ∏ i ∈ X, V i φ) (2^X.card) := by
  intro φ _ f hf
  have H (i) (hi : i ∈ X) := hv i φ f (fun x hx => hf.2 x (hx.symm ▸ hi))
  have hd (i) (hi : i ∈ X) := (H i hi).1
  refine ⟨contDiff_prod hd,(Jn_prod_le _ hd 0).trans ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_prod (fun i _ => Volume.siteG_one hk φ i)))
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Jn_nonneg ..) (fun i hi => (H i hi).2)

lemma family_cost (hv : Single h V) (hp : 0 ≤ κ) (hn : ∀ Y, 0 ≤ w Y)
    (hu : ∀ Y, NineBound h κ Y (U Y) (w Y)) {B : Finset (Volume.Site a)}
    {A : Finset (Finset (Volume.Site a))} (hf : A ∈ fat Adj X B) (he : B ∪ Polymer.U A = X) :
    NineBound h κ X (fun φ => (∏ i ∈ B \ Polymer.U A, V i φ) * ∏ Y ∈ A, U Y φ)
      (2^B.card * ∏ Y ∈ A, w Y) := by
  have ht := compatible_prod A (mem_fams.mp (Volume.fat_info hf).1).2.2 (fun Y _ => hu Y)
  have hm := disjoint_mul (free hv hp (B \ Polymer.U A)) ht
    (disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2))
  erw [show B \ Polymer.U A ∪ Polymer.U A = B ∪ Polymer.U A by ext; simp,he] at hm
  exact mono hm (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_le_card sdiff_subset))
    (prod_nonneg fun Y _ => hn Y))

lemma unit_jet (hv : Single h V) (hp : 0 ≤ κ) (hn : ∀ Y, 0 ≤ w Y)
    (hu : ∀ Y, NineBound h κ Y (U Y) (w Y)) (B X : Finset (Volume.Site a)) :
    NineBound h κ X (fun φ => unitA Adj X (fun i => V i φ) (fun Y => U Y φ) B X)
      (unitCap w B X) := by
  unfold unitCap unitA
  apply summation
  intro A hA
  exact family_cost hv hp hn hu (mem_filter.mp hA).1 (mem_filter.mp hA).2

lemma unit_change (hv : Single h V) (hp : 0 ≤ κ) (hn : ∀ Y, 0 ≤ w Y)
    (hu : ∀ Y, NineBound h κ Y (U Y) (w Y)) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (B X : Finset (Volume.Site a)) :
    NineBound h κ X (fun φ => unitA Adj X (fun i => V i φ) (fun Y => U Y φ) B X -
      (if X = B then ∏ i ∈ B, V i φ else 0))
      (b * unitCap (fun Y => w Y/b) B X) := by
  have he (φ : Sm) : unitA Adj X (fun i => V i φ) (fun Y => U Y φ) B X -
      (if X = B then ∏ i ∈ B, V i φ else 0) =
      ∑ A ∈ (fat Adj X B).filter (fun A => B ∪ Polymer.U A = X ∧ A.Nonempty),
        (∏ i ∈ B \ Polymer.U A, V i φ) * ∏ Y ∈ A, U Y φ := by
    rw [unitA_split]
    split_ifs <;> simp only [add_sub_cancel_left,zero_add,sub_zero] <;> congr!
  simp_rw [he]
  unfold unitCap
  rw [mul_sum]
  let I := (fat Adj X B).filter (fun A => B ∪ Polymer.U A = X ∧ A.Nonempty)
  have hi : I ⊆ (fat Adj X B).filter (fun A => B ∪ Polymer.U A = X) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  refine mono (summation I (w := fun A => (2:ℝ)^B.card * ∏ Y ∈ A, w Y)
    (fun A hA => family_cost hv hp hn hu (mem_filter.mp hA).1 (mem_filter.mp hA).2.1)) ?_
  have hpos := hb.1
  refine (sum_le_sum fun A hA => ?_).trans (sum_le_sum_of_subset_of_nonneg hi ?_)
  · have hne := (mem_filter.mp hA).2.2
    rw [prod_div_distrib,prod_const,mul_left_comm b,← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity),mul_comm b]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hb.1.le hb.2 hne.card_pos.ne')
      (prod_nonneg fun Y _ => hn Y)
  · intro A _ _
    exact mul_nonneg hb.1.le (mul_nonneg (by positivity) (prod_nonneg fun Y _ =>
      div_nonneg (hn Y) hb.1.le))

end
end ConformalQFT.Lattice.Mesh.Quotient.Marks
