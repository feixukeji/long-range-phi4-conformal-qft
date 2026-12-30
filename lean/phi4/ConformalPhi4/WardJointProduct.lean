import ConformalPhi4.WardJointAverage

/-! Multiply compatible local kernels before averaging, charging each
occupied fine block exactly once in both regulators. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 650000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {y : Blk} {X Y Z : Finset Blk} {p : ℝ}
namespace Joint
variable {h κ α : ℝ}

def massBlock (α : ℝ) (ζ : Field σ hσ Y) (x : Blk) : ℝ :=
  if hx : x ∈ Y then Real.exp (α * ‖(ζ.val.ofLp ⟨x,hx⟩).ofLp (zeroIndex σ)‖ ^ 2) else 1

def block (κ α : ℝ) (ζ φ : Field σ hσ Y) (x : Blk) : ℝ :=
  regBlock κ (ζ+φ) x * regBlock κ φ x * (regBlock κ ζ x * massBlock α ζ x)

lemma mass_restrict (α : ℝ) (ζ : Field σ hσ Y) (hs : X ⊆ Y) :
    Real.exp (α * massEnergy (restrictField hs ζ)) = ∏ x ∈ X, massBlock α ζ x := by
  rw [massEnergy,mul_sum,Real.exp_sum,← prod_coe_sort X]
  exact prod_congr rfl fun x _ => by rw [massBlock,dif_pos (hs x.property)]; rfl

lemma joint_restrict (κ α : ℝ) (ζ φ : Field σ hσ Y) (hs : X ⊆ Y) :
    jointReg κ α (restrictField hs ζ) (restrictField hs φ) = ∏ x ∈ X, block κ α ζ φ x := by
  simp only [jointReg,fluctReg,← map_add,reg_restrict,mass_restrict,block,prod_mul_distrib]

lemma block_nonneg (κ α : ℝ) (ζ φ : Field σ hσ Y) (x : Blk) : 0 ≤ block κ α ζ φ x := by
  unfold block regBlock massBlock
  split_ifs <;> positivity

abbrev Kernel (σ : ℕ) (hσ : 2 ≤ σ) (X : Finset Blk) :=
  Field σ hσ X → Field σ hσ X → ℂ

structure Bound (h κ α : ℝ) (F : Kernel σ hσ X) (N : ℝ≥0∞) : Prop where
  smooth : ContDiff ℝ 9 (Function.uncurry F)
  regular : ∀ ζ, Regular (F ζ)
  finite : N ≠ ⊤
  crude : ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ ζ φ,
    fieldJet h (F ζ) φ ≤ b * ENNReal.ofReal (largeReg κ (ζ+φ))
  jet : ∀ ζ φ, fieldJet h (F ζ) φ ≤ N * ENNReal.ofReal (jointReg κ α ζ φ)

variable {ι : Type} {s : ι → Finset Blk} {S : Finset ι}
  {F : ∀ i, Kernel σ hσ (s i)} {N : ι → ℝ≥0∞}

def piece (F : ∀ i, Kernel σ hσ (s i)) (i : ι) (ζ φ : Field σ hσ Y) :=
  if hi : s i ⊆ Y then F i (restrictField hi ζ) (restrictField hi φ) else 0

def pieces (F : ∀ i, Kernel σ hσ (s i)) (S : Finset ι) (ζ φ : Field σ hσ Y) :=
  ∏ i ∈ S, piece F i ζ φ

lemma pieces_jet (hh : 0 ≤ h) (hd : (↑S : Set ι).PairwiseDisjoint s)
    (hu : S.biUnion s = Y) (hr : ∀ i ∈ S, ∀ ζ, Regular (F i ζ))
    (ζ φ : Field σ hσ Y) (u : Blk → ℝ) (hn : ∀ x, 0 ≤ u x)
    (hb : ∀ i ∈ S, ∀ hi : s i ⊆ Y, fieldJet h (F i (restrictField hi ζ)) (restrictField hi φ)
      ≤ N i * ENNReal.ofReal (∏ x ∈ s i, u x)) :
    fieldJet h (pieces F S ζ) φ ≤ (∏ i ∈ S, N i) * ENNReal.ofReal (∏ x ∈ Y, u x) := by
  have hs (i) (hi : i ∈ S) : s i ⊆ Y := fun x hx => hu ▸ mem_biUnion.mpr ⟨i,hi,hx⟩
  have hp (i) (hi : i ∈ S) : Regular (piece (Y := Y) F i ζ) := by
    have he : piece (Y := Y) F i ζ = fun ψ => F i (restrictField (hs i hi) ζ)
        (restrictField (hs i hi) ψ) := funext fun _ => dif_pos (hs i hi)
    rw [he]; exact (hr i hi _).restrict _
  refine (fieldJet_prod_le hh S hp φ).trans ?_
  have hprod : ∏ x ∈ Y, u x = ∏ i ∈ S, ∏ x ∈ s i, u x := by rw [← hu,prod_biUnion hd]
  rw [hprod,ENNReal.ofReal_prod_of_nonneg (fun i _ => prod_nonneg fun x _ => hn x),← prod_mul_distrib]
  refine prod_le_prod' fun i hi => ?_
  have he : piece (Y := Y) F i ζ = fun ψ => F i (restrictField (hs i hi) ζ)
        (restrictField (hs i hi) ψ) := funext fun _ => dif_pos (hs i hi)
  rw [he]
  exact (fieldJet_restrict_le (hr i hi _) _ _ _).trans (hb i hi _)

theorem product (hh : 0 ≤ h) (hk : 0 ≤ κ) (hd : (↑S : Set ι).PairwiseDisjoint s)
    (hu : S.biUnion s = Y) (hf : ∀ i ∈ S, Bound h κ α (F i) (N i)) :
    Bound h κ α (pieces (Y := Y) F S) (∏ i ∈ S, N i) := by
  have hs (i) (hi : i ∈ S) : s i ⊆ Y := fun x hx => hu ▸ mem_biUnion.mpr ⟨i,hi,hx⟩
  have hr (i) (hi : i ∈ S) := (hf i hi).regular
  refine ⟨?_,?_,ENNReal.prod_ne_top fun i hi => (hf i hi).finite,?_,?_⟩
  · change ContDiff ℝ 9 (fun z : Field σ hσ Y × Field σ hσ Y => ∏ i ∈ S, piece F i z.1 z.2)
    refine contDiff_prod fun i hi => ?_
    simp only [piece,dif_pos (hs i hi)]
    let r : Field σ hσ Y →L[ℝ] Field σ hσ (s i) := ⟨_,continuous_restrictField (hs i hi)⟩
    exact (hf i hi).smooth.comp ((r.contDiff.comp contDiff_fst).prodMk (r.contDiff.comp contDiff_snd))
  · intro ζ
    refine Regular.prod S (F := fun i => piece F i ζ) fun i hi => ?_
    have he : piece (Y := Y) F i ζ = fun ψ => F i (restrictField (hs i hi) ζ)
        (restrictField (hs i hi) ψ) := funext fun _ => dif_pos (hs i hi)
    rw [he]; exact (hr i hi _).restrict _
  · choose! b hb hB using fun i hi => (hf i hi).crude
    refine ⟨∏ i ∈ S, b i, ENNReal.prod_ne_top hb, fun ζ φ => ?_⟩
    have he : largeReg κ (ζ+φ) = ∏ x ∈ Y, regBlock κ (ζ+φ) x :=
      reg_restrict κ (ζ+φ) (Subset.refl _)
    rw [he]
    refine pieces_jet hh hd hu hr ζ φ _ (fun x => zero_le_one.trans (regBlock_one hk _ x)) ?_
    intro i hi h
    rw [← reg_restrict κ (ζ+φ) h,map_add]
    exact hB i hi _ _
  · intro ζ φ
    have he : jointReg κ α ζ φ = ∏ x ∈ Y, block κ α ζ φ x :=
      joint_restrict κ α ζ φ (Subset.refl _)
    rw [he]
    refine pieces_jet hh hd hu hr ζ φ _ (block_nonneg κ α ζ φ) ?_
    intro i hi h
    rw [← joint_restrict κ α ζ φ h]
    exact (hf i hi).jet _ _

end Joint
end
end ConformalPhi4.BMS
