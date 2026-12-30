import ConformalQFT.TwistPassAverage

/-! Growth and measurability in the noise variable. Products on disjoint
sets preserve the power of the regulator. -/
namespace ConformalQFT.Lattice.Mesh.Quotient.Ordinary
open MeasureTheory Filter Topology Finset ConformalPhi4 Flow Flow.FC BMS Tiling Classical Moving
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

def weight (κ α : ℝ) (X : Finset Blk) (ζ : Sm) :=
  fluctReg (3*κ) α (restrict X ζ)

def Tame (κ α : ℝ) (X : Finset Blk) (d : ℕ) (f : ℕ → Sm → ℂ) : Prop :=
  ∃ M ≥ (0:ℝ), ∀ᶠ n in atTop, Measurable (f n) ∧ ∀ ζ, ‖f n ζ‖ ≤ M * weight κ α X ζ ^ d

variable {κ α : ℝ} {X Y : Finset Blk} {d e : ℕ} {f g : ℕ → Sm → ℂ}
    {ι : Type} {u : ι → ℕ → Sm → ℂ}

lemma weight_prod (κ α : ℝ) (X : Finset Blk) (ζ : Sm) :
    weight κ α X ζ = ∏ x ∈ X, Volume.Freg 6 (3*κ) α ζ x :=
  Volume.fluct_prod (by decide) _ _ _ _

lemma weight_one (hk : 0 < κ) (ha : 0 < α) (X : Finset Blk) (ζ : Sm) :
    1 ≤ weight κ α X ζ := fluct_one (by positivity) ha.le _

lemma weight_pos (κ α : ℝ) (X : Finset Blk) (ζ : Sm) : 0 < weight κ α X ζ :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma weight_mono (hk : 0 < κ) (ha : 0 < α) (h : X ⊆ Y) (ζ : Sm) :
    weight κ α X ζ ≤ weight κ α Y ζ := by
  rw [weight_prod,weight_prod]
  refine prod_le_prod_of_subset_of_one_le h (fun _ _ => mul_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le) fun x _ _ => ?_
  simpa only [weight_prod,prod_singleton] using weight_one hk ha {x} ζ

lemma Tame.zero (κ α : ℝ) (X : Finset Blk) (d : ℕ) :
    Tame κ α X d (fun _ _ => 0) :=
  ⟨0,le_rfl,Eventually.of_forall fun _ => ⟨measurable_const,by simp⟩⟩

lemma Tame.enlarge (hf : Tame κ α X d f) (hk : 0 < κ) (ha : 0 < α) (h : X ⊆ Y) (hd : d ≤ e) :
    Tame κ α Y e f := by
  obtain ⟨M,hM,H⟩ := hf
  refine ⟨M,hM,H.mono fun n hn => ⟨hn.1,fun ζ => (hn.2 ζ).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (weight_pos ..).le (weight_mono hk ha h ζ) d).trans
    (pow_le_pow_right₀ (weight_one hk ha Y ζ) hd)) hM

lemma Tame.add (hf : Tame κ α X d f) (hg : Tame κ α X d g) :
    Tame κ α X d (fun n ζ => f n ζ + g n ζ) := by
  obtain ⟨M,hM,H⟩ := hf
  obtain ⟨N,hN,G⟩ := hg
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [H,G] with n h₁ h₂
  exact ⟨h₁.1.add h₂.1,fun ζ => (norm_add_le ..).trans
    ((add_le_add (h₁.2 ζ) (h₂.2 ζ)).trans_eq (add_mul ..).symm)⟩

lemma Tame.mul (hf : Tame κ α X d f) (hg : Tame κ α X e g) :
    Tame κ α X (d+e) (fun n ζ => f n ζ * g n ζ) := by
  obtain ⟨M,hM,H⟩ := hf
  obtain ⟨N,hN,G⟩ := hg
  refine ⟨M*N,by positivity,?_⟩
  filter_upwards [H,G] with n h₁ h₂
  refine ⟨h₁.1.mul h₂.1,fun ζ => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm M N]
  exact mul_le_mul (h₁.2 ζ) (h₂.2 ζ) (norm_nonneg _) ((norm_nonneg _).trans (h₁.2 ζ))

lemma Tame.disjoint (hf : Tame κ α X d f) (hg : Tame κ α Y d g) (hd : Disjoint X Y) :
    Tame κ α (X ∪ Y) d (fun n ζ => f n ζ * g n ζ) := by
  obtain ⟨M,hM,H⟩ := hf
  obtain ⟨N,hN,G⟩ := hg
  refine ⟨M*N,by positivity,?_⟩
  filter_upwards [H,G] with n h₁ h₂
  refine ⟨h₁.1.mul h₂.1,fun ζ => ?_⟩
  rw [norm_mul,weight_prod,prod_union hd,← weight_prod,← weight_prod,mul_pow,mul_mul_mul_comm M N]
  exact mul_le_mul (h₁.2 ζ) (h₂.2 ζ) (norm_nonneg _) ((norm_nonneg _).trans (h₁.2 ζ))

lemma Tame.sum (s : Finset ι) (h : ∀ i ∈ s, Tame κ α X d (u i)) :
    Tame κ α X d (fun n ζ => ∑ i ∈ s, u i n ζ) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Tame.zero ..
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Tame.prod (s : Finset ι) (Y : ι → Finset Blk) (hd : (s : Set ι).PairwiseDisjoint Y)
    (h : ∀ i ∈ s, Tame κ α (Y i) d (u i)) :
    Tame κ α (s.biUnion Y) d (fun n ζ => ∏ i ∈ s, u i n ζ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,biUnion_empty]
    exact ⟨1,zero_le_one,Eventually.of_forall fun _ =>
      ⟨measurable_const,fun ζ => by simp [weight_prod]⟩⟩
  | @insert i s hi ih =>
    have hs : (s : Set ι) ⊆ ↑(insert i s) := coe_subset.mpr (subset_insert ..)
    have he : Disjoint (Y i) (s.biUnion Y) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (hd (mem_insert_self ..) (hs hj)
        (show i ≠ j from fun hij => hi (hij.symm ▸ hj))) hx hx'
    simp only [prod_insert hi,biUnion_insert]
    exact (h i (mem_insert_self ..)).disjoint
      (ih (fun _ hj _ hk => hd (hs hj) (hs hk)) fun j hj => h j (hs hj)) he

end
end ConformalQFT.Lattice.Mesh.Quotient.Ordinary
