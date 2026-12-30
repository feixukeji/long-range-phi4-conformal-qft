import ConformalQFT.RadialGapVolume

/-! Products against a real exponential, for either of the two weak
limits of the reference family. -/
namespace ConformalQFT.Radial
open MeasureTheory Filter Topology ConformalPhi4
open Abstract (lap HasExp scale)
noncomputable section
set_option maxHeartbeats 1600000
variable {n m : ℕ} {ν : Law} {f : Fin n → Test} {g : Test}

def poly (f : Fin n → Test) (φ : Config) := ∏ i, φ (f i)
def Compact (f : Fin n → Test) := ∀ i, HasCompactSupport (f i)
def mixed (ν : Law) (f : Fin n → Test) (g : Test) :=
  ∫ φ, poly f φ * Real.exp (φ g) ∂ν
def normalized (ν : Law) (f : Fin n → Test) (g : Test) := mixed ν f g / lap ν g

lemma continuous_poly (f : Fin n → Test) : Continuous (poly f) :=
  continuous_finsetProd _ fun i _ => FieldBorel.cont_ev (f i)

lemma poly_append (f : Fin n → Test) (h : Fin m → Test) (φ : Config) :
    poly (Fin.append f h) φ = poly f φ * poly h φ := by
  rw [poly,Fin.prod_univ_add]
  simp [poly]

lemma Compact.append {h : Fin m → Test} (hf : Compact f) (hh : Compact h) :
    Compact (Fin.append f h) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa using hf i
  | right i => simpa using hh i

lemma Compact.scale (hf : Compact f) (Δ t : ℝ) : Compact (fun i => scale Δ t (f i)) :=
  fun i => HasCompactSupport.smul_left (f := fun _ => (Real.exp t)^(Δ-3))
    ((hf i).comp_homeomorph (Abstract.dil t).toHomeomorph)

lemma mixed_int (he : HasExp ν) (hf : Compact f) (hg : HasCompactSupport g) :
    Integrable (fun φ => poly f φ * Real.exp (φ g)) ν := by
  induction n generalizing g with
  | zero => simpa [poly] using he g hg
  | succ n ih =>
    let h := fun i : Fin n => f i.succ
    have ht : Compact h := fun i => hf _
    have h₁ := ih ht (show HasCompactSupport (g+f 0 : Test) from hg.add (hf 0))
    have h₂ := ih ht (show HasCompactSupport (g-f 0 : Test) from hg.sub (hf 0))
    refine (h₁.abs.add h₂.abs).mono'
      ((continuous_poly f).mul (FieldBorel.cont_ev g).rexp).aestronglyMeasurable
      (ae_of_all _ fun φ => ?_)
    simp only [poly,h,Real.norm_eq_abs,Fin.prod_univ_succ,Pi.add_apply,abs_mul,Real.abs_exp,
      map_add,map_neg,sub_eq_add_neg,Real.exp_add]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ExpWard.abs_le_exp_add_exp (φ (f 0))) (abs_nonneg _)) (Real.exp_pos _).le).trans_eq (by ring)

lemma poly_int (he : HasExp ν) (hf : Compact f) : Integrable (poly f) ν := by
  simpa using mixed_int he hf (show HasCompactSupport (0:Test) from HasCompactSupport.zero)

lemma mixed_zero (ν : Law) [IsProbabilityMeasure ν] (f : Fin n → Test) :
    normalized ν f 0 = ∫ φ, poly f φ ∂ν := by
  simp [normalized,mixed,lap]

section
variable {ι : Type} {l : Filter ι} [l.NeBot] {μ : ι → Law} {Z : Test → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]

lemma weak_real (hw : WeakLim μ l ν) {u : Config → ℝ} (hu : Continuous u)
    (hi : ∀ i, Integrable (fun φ => (u φ)^2) (μ i)) {B : ℝ}
    (hb : ∀ᶠ i in l, (∫ φ, (u φ)^2 ∂μ i) ≤ B) :
    Tendsto (fun i => ∫ φ, u φ ∂μ i) l (𝓝 (∫ φ, u φ ∂ν)) := by
  have hh (v : Config → ℝ) (hv : Continuous v) (hp : ∀ φ, 0 ≤ v φ)
      (hle : ∀ φ, v φ ≤ |u φ|) :
      (∀ i, Integrable v (μ i)) ∧ Integrable v ν ∧
        Tendsto (fun i => ∫ φ, v φ ∂μ i) l (𝓝 (∫ φ, v φ ∂ν)) := by
    have hs (φ) : v φ ^ 2 ≤ u φ ^ 2 :=
      (pow_le_pow_left₀ (hp φ) (hle φ) 2).trans_eq (sq_abs _)
    have h₁ (i) : Integrable v (μ i) :=
      ((integrable_const (1:ℝ)).add (hi i)).mono' hv.aestronglyMeasurable (ae_of_all _ fun φ => by
        rw [Real.norm_of_nonneg (hp φ)]
        change v φ ≤ 1 + u φ^2
        nlinarith [hs φ,sq_nonneg (v φ-1)])
    have h₂ (i) : Integrable (fun φ => v φ ^ 2) (μ i) :=
      (hi i).mono' (hv.pow 2).aestronglyMeasurable (ae_of_all _ fun φ =>
        (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hs φ))
    exact ⟨h₁,Limit.weak_moment hw hv hp h₁ h₂ (B := B)
      (hb.mono fun i h => (integral_mono (h₂ i) (hi i) hs).trans h)⟩
  obtain ⟨ha,ha',hta⟩ := hh _ (hu.max continuous_const) (fun _ => le_max_right ..)
    (fun _ => max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨hc,hc',htc⟩ := hh _ (hu.neg.max continuous_const) (fun _ => le_max_right ..)
    (fun _ => max_le (neg_le_abs _) (abs_nonneg _))
  have he : (fun φ => max (u φ) 0) - (fun φ => max ((-u) φ) 0) = u :=
    funext fun _ => max_zero_sub_max_neg_zero_eq_self _
  have h := hta.sub htc
  rw [← integral_sub' ha' hc',he] at h
  exact h.congr fun i => by rw [← integral_sub' (ha i) (hc i),he]

theorem normalized_limit (hz : Limit.LaplaceLimit μ l Z) (hw : WeakLim μ l ν)
    (hf : Compact f) (hg : HasCompactSupport g) :
    Tendsto (fun i => normalized (μ i) f g) l (𝓝 (normalized ν f g)) := by
  let u := fun φ => poly f φ * Real.exp (φ g)
  have hu : Continuous u := (continuous_poly f).mul (FieldBorel.cont_ev g).rexp
  have he : (fun φ => u φ ^ 2) =
      fun φ => poly (Fin.append f f) φ * Real.exp (φ (g+g)) := by
    funext φ
    rw [poly_append,map_add,Real.exp_add]
    unfold u
    ring
  have hi (i) : Integrable (fun φ => u φ^2) (μ i) := by
    rw [he]; exact mixed_int (hz.1 i) (hf.append hf) (hg.add hg)
  let h := Fin.append (Fin.append f f) (Fin.append f f)
  let b : Test := (g+g)+(g+g)
  have hb : HasCompactSupport b := (hg.add hg).add (hg.add hg)
  have ht : Compact h := (hf.append hf).append (hf.append hf)
  have hle (φ) : u φ ^ 2 ≤ poly h φ + Real.exp (φ b) := by
    have hs := sq_nonneg ((poly f φ)^2 - Real.exp (φ g)^2)
    simp only [h,b,poly_append,map_add,Real.exp_add,u]
    nlinarith [sq_nonneg (poly f φ * Real.exp (φ g))]
  have hlim : Tendsto (fun i => mixed (μ i) f g) l (𝓝 (mixed ν f g)) := by
    refine weak_real hw hu hi (B := (∫ φ, poly h φ ∂ν)+1+(Z b+1)) ?_
    filter_upwards [((hz.products hw h ht).2.eventually_le_const (lt_add_one _)),
      hz.eventually hb] with i h₁ h₂
    have h₃ := poly_int (hz.1 i) ht
    refine (integral_mono (hi i) (h₃.add (hz.1 i _ hb)) hle).trans ?_
    rw [integral_add' h₃ (hz.1 i _ hb)]
    exact add_le_add h₁ h₂
  obtain ⟨hv,hl⟩ := hz.identify hw
  have hden := hz.2 g hg
  rw [← hl g hg] at hden
  exact hlim.div hden (integral_exp_pos (hv g hg)).ne'
end

end
end ConformalQFT.Radial
