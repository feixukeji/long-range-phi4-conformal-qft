import ConformalPhi4.WardRegularStep
import ConformalPhi4.WardLinear

/-! A full background plus a single anchored perturbation is affine in its amplitude.
No uncovered weight has to vanish in this formulation. -/

open Finset MeasureTheory Filter
namespace ConformalPhi4
open Polymer Cluster Extraction Classical

namespace Ins.Comb
variable {ι R : Type*} [CommRing R] {p : Prop} {a b x y z : R}

theorem diagonal (hab : a+b = 1) (x : R) : Comb p a b x x x :=
  ⟨fun _ => by rw [← add_mul,hab,one_mul],fun _ => ⟨rfl,rfl⟩⟩

theorem sub_const (h : Comb p a b x y z) (hab : a+b = 1) (c : R) :
    Comb p a b (x-c) (y-c) (z-c) := by
  refine ⟨fun hp => ?_,fun hn => ⟨congrArg (· - c) (h.2 hn).1,congrArg (· - c) (h.2 hn).2⟩⟩
  rw [h.1 hp,mul_sub,mul_sub,sub_add_sub_comm,← add_mul,hab,one_mul]

theorem prod_affine {T : ι → ι → Prop} (hr : ∀ i, T i i) {l : ι}
    {K A B : Finset ι → R} {S : Finset (Finset ι)}
    (hs : PW (Apart T) id S) (hab : a+b = 1)
    (h : ∀ X, Comb (l ∈ X) a b (K X) (A X) (B X)) (hp : l ∈ U S → p) :
    Comb p a b (∏ X ∈ S, K X) (∏ X ∈ S, A X) (∏ X ∈ S, B X) := by
  by_cases hl : l ∈ U S
  · exact ⟨fun _ => Comb.prod hr hs h hl,fun hn => False.elim (hn (hp hl))⟩
  have ho (X) (hx : X ∈ S) : l ∉ X := fun hm => hl (mem_U.mpr ⟨X,hx,hm⟩)
  have hA := prod_congr (rfl : S = S) (fun X hx => ((h X).2 (ho X hx)).1)
  have hB := prod_congr (rfl : S = S) (fun X hx => ((h X).2 (ho X hx)).2)
  rw [← hA,← hB]; exact diagonal hab _

lemma integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F G H : Ω → ℂ}
    {a b : ℂ} (h : ∀ ω, Comb p a b (F ω) (G ω) (H ω))
    (hg : Integrable G μ) (hh : Integrable H μ) :
    Comb p a b (∫ ω, F ω ∂μ) (∫ ω, G ω ∂μ) (∫ ω, H ω ∂μ) := by
  constructor
  · intro hp
    simp_rw [fun ω => (h ω).1 hp]
    rw [integral_add (hg.const_mul a) (hh.const_mul b),integral_const_mul,integral_const_mul]
  · intro hn
    exact ⟨integral_congr_ae (Eventually.of_forall fun ω => ((h ω).2 hn).1),
      integral_congr_ae (Eventually.of_forall fun ω => ((h ω).2 hn).2)⟩

theorem extr_affine {T : ι → ι → Prop} (hr : ∀ i, T i i) {l : ι}
    {K A B : Finset ι → R} (hab : a+b = 1)
    (h : ∀ X, Comb (l ∈ X) a b (K X) (A X) (B X))
    (Λ : Finset ι) (w : ι → R) (f fi : Finset ι → ι → R) (S : Finset (Finset ι)) (Z : Finset ι) :
    Comb (l ∈ Z) a b (extr T Λ w K f fi S Z) (extr T Λ w A f fi S Z)
      (extr T Λ w B f fi S Z) := by
  have ht (X) : Comb (l ∈ X) a b (Kt T w K f S X) (Kt T w A f S X) (Kt T w B f S X) :=
    (h X).sub_const hab _
  unfold extr Extraction.act
  refine Comb.sum fun C hC => ?_
  unfold term
  split_ifs with ho
  · refine ((Comb.mul_left (prod_affine hr ho.1 hab ht ?_) _).mul_right _)
    intro hl
    rw [← (mem_filter.mp hC).2]
    obtain ⟨X,hX,hl⟩ := mem_U.mp hl
    exact mem_biUnion.mpr ⟨_,mem_toLeft.mp hX,hl⟩
  · exact Comb.zero

end Ins.Comb

namespace BMS
open Flow Flow.FC Tiling Ins
noncomputable section
variable {σ L : ℕ} {hσ : 2 ≤ σ} {y : Blk} {a b : ℂ}

def LineAt (y : Blk) (a b : ℂ) (K A B : ∀ X, Activity σ hσ X) : Prop :=
  ∀ X, ∀ φ, Comb (y ∈ X) a b (K X φ) (A X φ) (B X φ)

theorem perturb_line (K w : ∀ X, Activity σ hσ X) (hw : ∀ X, y ∉ X → ∀ φ, w X φ = 0)
    (z : ℂ) : LineAt y (1-z) z (perturb K w z) K (perturb K w 1) := by
  intro X φ
  change Comb _ _ _ (K X φ + z * w X φ) (K X φ) (K X φ + 1 * w X φ)
  refine ⟨fun _ => by ring,fun hn => ?_⟩
  simp [hw X hn]

theorem LineAt.extraction {K A B : ∀ X, Activity σ hσ X}
    (h : LineAt y a b K A B) (hab : a+b = 1) (hl : 0 < L) (e : ℝ) (D : Cov)
    (μ : Measure Sm) (u : StepInput σ hσ) (Z) (φ : Field σ hσ Z) :
    Comb (y ∈ Z) a b (extractBackground L e D μ u K Z φ)
      (extractBackground L e D μ u A Z φ) (extractBackground L e D μ u B Z φ) := by
  unfold extractBackground extractionFor
  split_ifs
  · unfold extractStep
    refine Comb.mul_left (Comb.extr_affine (tch_refl hl) hab ?_ _ _ _ _ _ _) _
    intro X
    split_ifs
    · exact h X _
    · exact Comb.zero
  · exact Comb.zero

open Reblock
variable {K₁ K₀ Kv CL A κ κ' c γ G e gbar p : ℝ}
  {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D}
  {g m : ℂ} {K U V : ∀ X, Activity σ hσ X} {Z : Finset Blk}

theorem LineAt.read {Y : Finset Blk} (h : LineAt y a b K U V) (φ : Field σ hσ Y)
    (X : Finset Blk) : Comb (y ∈ X) a b (readSub K X φ) (readSub U X φ) (readSub V X φ) := by
  unfold readSub
  split_ifs
  · exact h X _
  · exact Comb.zero

set_option maxHeartbeats 1200000 in
theorem LocalEstimates.affine_fine
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hL : Odd L) (hz : IsPoly L 1 Z)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hg : 0 < gbar)
    (hc : InCouplingRange A gbar (1/6) g m) (hh : 0 < activityRadius c gbar)
    (hl : LineAt y a b K U V) (hab : a+b = 1)
    (hu : ∀ X, fieldNorm (activityRadius c gbar) κ (U X) ≠ ⊤)
    (hv : ∀ X, fieldNorm (activityRadius c gbar) κ (V X) ≠ ⊤)
    {r : Sm → ℝ} (hm : Measurable r)
    (hr : Integrable (fun ζ => |r ζ| * largeReg (2*κ) (restrictSmooth σ hσ (kids L Z) ζ)) M.P)
    (ct : ℝ) (φ : Field σ hσ (kids L Z)) :
    let F := fun W => onFine L M.P r g m ((D.C:E3 → ℝ) 0) ct W Z φ
    Comb (up (L := L) y ∈ Z) a b (F K) (F U) (F V) := by
  dsimp only
  unfold onFine 𝒮 Extraction.act
  refine Comb.sum fun C hC => ?_
  have hsub : occ C ⊆ kids L Z := by
    intro x hx
    apply (mem_kids hL (i := 0) hz.2).mpr
    rw [← (mem_filter.mp hC).2]
    exact mem_supp_cl hx
  unfold wgt
  split_ifs with ho
  · refine Comb.mul_right ?_ _
    simp only [Pi.mul_apply,Finset.prod_apply]
    have ht := H.compatible_regular hk ha hg hc (kids_level hL (i := 0) hz.2) hh U
      (fun X _ => hu X) hm hr hsub hL.pos ho ct
    have ht' := H.compatible_regular hk ha hg hc (kids_level hL (i := 0) hz.2) hh V
      (fun X _ => hv X) hm hr hsub hL.pos ho ct
    refine Comb.integral (fun ζ => ?_) ?_ ?_
    · refine Comb.mul_left (Comb.mul_right (Comb.prod_affine (tch_refl hL.pos) ho.1 hab
        (hl.read _) ?_) _) _
      exact fun h => (mem_kids hL (i := 0) hz.2).mp (hsub (mem_union_left _ h))
    · simpa only [mul_assoc] using ht.1 φ
    · simpa only [mul_assoc] using ht'.1 φ
  · exact Comb.zero

theorem LocalEstimates.affine_fluctuation
    (H : LocalEstimates K₁ K₀ Kv CL A κ κ' c γ G σ L hσ e gbar p D M)
    (hL : Odd L)
    (hk : 0 ≤ κ) (ha : 0 ≤ fluctuationStrength L e κ') (hg : 0 < gbar)
    (hc : InCouplingRange A gbar (1/6) g m) (hh : 0 < activityRadius c gbar)
    (hl : LineAt y a b K U V) (hab : a+b = 1)
    (hu : ∀ X, fieldNorm (activityRadius c gbar) κ (U X) ≠ ⊤)
    (hv : ∀ X, fieldNorm (activityRadius c gbar) κ (V X) ≠ ⊤)
    {P : ∀ l : Blk, DoubleActivity σ hσ {l}} (hP : IsLocalP L e D.cov g m P)
    (φ : Field σ hσ Z) :
    let F := fun W : ∀ X, Activity σ hσ X =>
      fluctuationFor L hL e D.cov M.P g m (fun X => (W X).shift) P Z φ
    Comb (up (L := L) y ∈ Z) a b (F K) (F U) (F V) := by
  dsimp only
  by_cases hz : IsPoly L 1 Z
  · rw [fluctuationFor_onFine hL hz K hP,fluctuationFor_onFine hL hz U hP,
      fluctuationFor_onFine hL hz V hP]
    exact H.affine_fine hL hz hk ha hg hc hh hl hab hu hv measurable_const
      (by simp only [abs_one,one_mul]; exact H.largeReg_double hk (kids_level hL (i := 0) hz.2) ha) _ _
  · simp only [fluctuationFor,if_neg hz]; exact Comb.zero

end
end BMS
end ConformalPhi4
