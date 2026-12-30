import ConformalPhi4.WardVacuum

/-! An independent ordinary amplitude for the integrated gas and its extraction. -/
open MeasureTheory Finset
namespace ConformalPhi4.BMS.StepLine
noncomputable section
open Flow Flow.FC Tiling Extraction Classical

variable {σ L : ℕ} {hσ : 2 ≤ σ} {hL : Odd L} {y : Blk} {Z : Finset Blk}
  {K₁ e : ℝ} {D : CovarianceData K₁ σ L e} {M : FluctuationLaw D} {u : StepInput σ hσ}
  {K w : ∀ X, Activity σ hσ X} (T : StepLine M hL u K w y)

def inserted (X) := (T.J 1 X).add ((T.J 0 X).smul (-1:ℂ))
def mixture (τ z : ℂ) := paint (T.J 0) T.inserted τ z

def crossing (τ z : ℂ) : RemainderData σ hσ :=
  extractionFor L e D.cov u.g u.m (T.mixture τ z)
    (fun W l => τ * stepF₀ L e D.cov M.P u W l)
    (fun W l x => τ * stepF₁ L e D.cov M.P u W l x)

def enlarged : RemainderData σ hσ := T.marked - (fun X => (T.inserted X).toFun)

lemma insert_eq (X) (φ : Field σ hσ X) :
    T.inserted X φ = T.J 1 X φ - T.J 0 X φ := by
  change T.J 1 X φ + (-1:ℂ)*T.J 0 X φ = _
  ring

lemma mixture_eq (τ z : ℂ) (X) (φ : Field σ hσ X) :
    T.mixture τ z X φ = τ * T.J 0 X φ + z * T.inserted X φ := rfl

lemma mixture_supported (τ z : ℂ) : SupportedOnPolymers L 1 (fun X => T.mixture τ z X) := by
  intro X hx φ
  have hh (t) : T.J t X φ = 0 := T.support _ _ hx _
  change T.mixture τ z X φ = 0
  rw [mixture_eq,insert_eq,hh,hh]; ring

theorem crossing_one (z : ℂ) : T.crossing 1 z = T.output z := by
  have he : T.mixture 1 z = T.J z := by
    funext X
    suffices eq : (T.mixture 1 z X).toFun = (T.J z X).toFun by
      generalize T.mixture 1 z X = V at eq ⊢
      generalize T.J z X = W at eq ⊢
      cases V; cases W; cases eq; rfl
    funext φ
    rw [mixture_eq,insert_eq]
    by_cases hx : up (L := L) y ∈ X
    · rw [(T.affine z X φ).1 hx]; ring
    · obtain ⟨h,h'⟩ := (T.affine z X φ).2 hx
      rw [← h,← h']; ring
  simp only [crossing,he,one_mul]; rfl

theorem crossing_zero (z : ℂ) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.crossing 0 z Z φ = z * T.inserted Z φ := by
  simp only [crossing,zero_mul]
  rw [extractionFor_zero _ _ _ _ _ hz,mixture_eq,zero_mul,zero_add]

lemma crossing_eq (z : ℂ) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.crossing 1 z Z φ - T.crossing 0 z Z φ - (T.crossing 1 0 Z φ - T.crossing 0 0 Z φ) =
      z*T.enlarged Z φ := by
  rw [crossing_one,crossing_one,crossing_zero _ _ hz,crossing_zero _ _ hz,T.output_eq z]
  simp only [enlarged,Pi.sub_apply]
  ring

lemma crossing_affine (z : ℂ) (Z) (hz : IsPoly L 1 Z) (φ : Field σ hσ Z) :
    T.crossing 1 z Z φ - T.crossing 0 z Z φ - (T.crossing 1 0 Z φ - T.crossing 0 0 Z φ) =
      z * (T.crossing 1 1 Z φ - T.crossing 0 1 Z φ - (T.crossing 1 0 Z φ - T.crossing 0 0 Z φ)) := by
  rw [T.crossing_eq z hz,T.crossing_eq 1 hz,one_mul]

lemma crossing_diff :
    (T.crossing 1 1 - T.crossing 0 1) - (T.crossing 1 0 - T.crossing 0 0) = T.enlarged := by
  funext X φ
  by_cases hx : IsPoly L 1 X
  · simpa only [one_mul,Pi.sub_apply] using T.crossing_eq 1 hx φ
  · have hz (τ z) : T.crossing τ z X φ = 0 :=
      extractionFor_supported _ _ _ _ _ _ _ _ X hx φ
    have hj (z) : T.J z X φ = 0 := T.support _ _ hx _
    simp only [enlarged,Pi.sub_apply,hz,T.supported_marked _ hx,T.insert_eq,hj,sub_zero]

theorem split_remainder : T.marked - T.bare = T.attached + T.enlarged := by
  funext X φ
  simp only [attached,enlarged,Pi.sub_apply,Pi.add_apply,T.insert_eq]
  ring

set_option maxHeartbeats 1000000 in
theorem crossing_entire (ht : ∀ l ∈ Z, TraceBound σ hσ {l}) (hz : IsPoly L 1 Z) (z : ℂ) :
    EntireJet 9 (fun τ => T.crossing τ z Z) := by
  let V := Field σ hσ Z
  let v := fun l (φ : V) => if hl : l ∈ Z then Complex.exp
    (-coarsePotential L e D.cov u.g u.m (restrictField (singleton_subset_iff.mpr hl) φ)) else 1
  let k := fun X τ (φ : V) => readSub (T.mixture τ z) X φ
  let f := fun W l (τ : ℂ) (φ : V) => if hl : l ∈ Z then
    τ * stepF₀ L e D.cov M.P u W l + τ * stepF₁ L e D.cov M.P u W l
      (restrictField (singleton_subset_iff.mpr hl) φ) else 0
  have hv (l) : Regular (v l) := by
    unfold v
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl,coarsePotential]
      exact (((ht l hl).potential_regular MeasurableSet.univ _ _ _).restrict _).neg.exp
    · simp only [dif_neg hl]; exact Regular.const _
  have hk (X) : EntireJet 9 (k X) := by
    have he : k X = fun τ φ => τ * readSub (T.J 0) X φ + z * readSub T.inserted X φ := by
      funext τ φ
      unfold k readSub; split
      · rw [mixture_eq]
      · ring
    rw [he]
    exact ((EntireJet.scalar differentiable_id).mul (readSub_regular (T.J 0) X Z).fixed).add
      (((Regular.const z).mul (readSub_regular T.inserted X Z)).fixed)
  have hf (W l) : EntireJet 9 (f W l) := by
    unfold f
    by_cases hl : l ∈ Z
    · simp only [dif_pos hl]
      have hr : Regular (stepF₁ L e D.cov M.P u W l) := (ht l hl).extract_regular D hL _ _ _
      exact (EntireJet.scalar (differentiable_id.mul (differentiable_const _))).add
        ((EntireJet.scalar differentiable_id).mul ((hr.restrict _).fixed))
    · simp only [dif_neg hl]; exact EntireJet.fixed contDiff_const
  have hn (W l) : EntireJet 9 (fun τ φ => -f W l τ φ) := by
    simpa only [zero_sub] using (EntireJet.fixed (contDiff_const (c := (0:ℂ)))).sub (hf W l)
  have hE : Differentiable ℂ (fun τ : ℂ => (∏ l ∈ Z, Complex.exp
      (∑ W ∈ sm L l, τ * stepF₀ L e D.cov M.P u W l))⁻¹) := by
    simp only [← Complex.exp_sum,← Complex.exp_neg]
    fun_prop
  unfold crossing extractionFor
  simp only [if_pos hz,extractStep,extr,Extraction.act]
  refine (EntireJet.scalar hE).mul (EntireJet.sum _ fun C _ => ?_)
  unfold term
  by_cases ho : Valid (Tch L) C
  · simp only [if_pos ho,Kt,Jp,Extraction.act]
    refine ((EntireJet.prod _ fun l _ => (hv l).fixed.mul
      (EntireJet.prod _ fun W _ => (hf W l).exp)).mul (EntireJet.prod _ fun Y _ => ?_)).mul
      (EntireJet.prod _ fun W _ => (EntireJet.prod _ fun l _ => (hn W l).exp).sub
        (EntireJet.fixed contDiff_const))
    exact (hk Y).sub ((EntireJet.prod _ fun l _ => (hv l).fixed).mul
      (EntireJet.sum _ fun S _ => EntireJet.prod _ fun W _ =>
        (EntireJet.prod _ fun l _ => (hf W l).exp).sub (EntireJet.fixed contDiff_const)))
  · simp only [if_neg ho]; exact EntireJet.fixed contDiff_const

end
end ConformalPhi4.BMS.StepLine
