import ConformalQFT.WightmanReflect
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A projective transformation preserving the Wick real form acts on
Schwinger functions by the product of its local conformal factors. -/
open MeasureTheory Set Filter Topology ConformalPhi4 Flow.FC
open scoped ComplexConjugate
namespace ConformalQFT.Spacetime.Projective
open Wick
noncomputable section
set_option maxHeartbeats 1250000
variable {A : End} {n : ℕ} {x : Sites n} {z : TubePoint} {Δ : ℝ}

def factor (Δ : ℝ) (q : ℂ) : ℂ := q ^ ((-Δ : ℝ) : ℂ)
def multiplier (Δ : ℝ) (A : End) (z : Points n) : ℂ := ∏ i, factor Δ (denom A (z i))
def mapped (A : End) (z : Points n) : Points n := act A ∘ z

lemma factor_real {q : ℂ} (hr : conj q = q) (hp : 0 < q.re) (Δ : ℝ) :
    factor Δ q = ↑(q.re^(-Δ)) := by
  rw [factor,Complex.ofReal_cpow hp.le,Complex.conj_eq_iff_re.mp hr]

lemma pos_ne {q : ℂ} (h : 0 < q.re) : q ≠ 0 := fun he => by simp [he] at h

lemma tau_wick (x : R3) : tau (embed (wick x)) = embed (wick x) := by
  funext i
  by_cases h : i = 0
  · rw [h,tau_first]; simp [embed,wick]
  rw [tau_other h]
  fin_cases i <;> simp_all [embed,sqr,wick,show conj (2:ℂ) = 2 by
    rw [← one_add_one_eq_two,map_add,map_one]]

lemma tau_decode {u : Space} (h : tau u = u) :
    conj (u 3) = u 3 ∧ ∃ x : R3, (fun i : Fin 3 => u (i.castAdd 2)/u 3) = wick x := by
  have h₃ := (tau_other (show (3:Fin 5) ≠ 0 by decide) u).symm.trans (congrFun h 3)
  let w (i : Fin 3) := u (i.castAdd 2)/u 3
  have h₀ : conj (w 0) = -w 0 := by
    change conj (u 0/u 3) = -(u 0/u 3)
    have he := congrFun h 0
    rw [tau_first] at he
    rw [map_div₀,h₃,← neg_div,show conj (u 0) = -u 0 by rw [← neg_eq_iff_eq_neg]; exact he]
  have hr (i : Fin 3) (hi : i ≠ 0) : conj (w i) = w i := by
    rw [show w i = _ from (rfl : w i = u (i.castAdd 2)/u 3),map_div₀,h₃,
      ← tau_other (show i.castAdd 2 ≠ 0 by
        intro e; apply hi; exact Fin.ext (congrArg (@Fin.val 5) e)) u,h]
  refine ⟨h₃,back w,?_⟩
  have ht : (w 0).re = 0 := by
    have he := congrArg Complex.re h₀
    simp only [Complex.conj_re,Complex.neg_re] at he
    linarith
  change w = wick (back w)
  funext i
  fin_cases i
  · exact Complex.ext (by simpa [back,wick] using ht) (by simp [back,wick])
  · exact (Complex.conj_eq_iff_re.mp (hr 1 (by decide))).symm
  · exact (Complex.conj_eq_iff_re.mp (hr 2 (by decide))).symm

lemma wick_decode (ht : ∀ u, tau (A u) = A (tau u)) (x : R3) :
    conj (denom A (wick x)) = denom A (wick x) ∧ ∃ y, act A (wick x) = wick y :=
  tau_decode (u := A (embed (wick x))) (by rw [ht,tau_wick])

lemma wick_distance (hA : Orthogonal A) {a b u v : R3}
    (ha : 0 < (denom A (wick a)).re) (hb : 0 < (denom A (wick b)).re)
    (h₁ : conj (denom A (wick a)) = denom A (wick a))
    (h₂ : conj (denom A (wick b)) = denom A (wick b))
    (hu : act A (wick a) = wick u) (hv : act A (wick b) = wick v) :
    ‖a-b‖^2 = (denom A (wick a)).re*(denom A (wick b)).re*‖u-v‖^2 := by
  have h := distance hA (pos_ne ha) (pos_ne hb)
  rw [hu,hv,← wick_sub,← wick_sub,sqr_wick,sqr_wick] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp h₁,
    Complex.conj_eq_iff_re.mp h₂]
  exact h

variable {ν : Law} [IsProbabilityMeasure ν] {S : Moments}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Word → H}

lemma wick_form (hi : IsScaleInvariantField Δ ν) (hc : HasPointwiseCorrelations ν S)
    (hv : RealizesWords ν V) (he : ∀ f : Test, Integrable (fun φ => Real.exp (φ f)) ν)
    (hd : Δ ≤ 1) (hg : GloballyConformal Δ S)
    (hA : Orthogonal A) (ht : ∀ u, tau (A u) = A (tau u))
    (h₀ : 0 < (denom A 0).re) (hx : ordered x) (hn : ∀ i, x i ≠ 0)
    (hp : ∀ i, 0 < (denom A (wick (x i))).re) (hy : mapped A (rotate x) ∈ tube n) :
    scalar V (rotate x) =
      multiplier Δ A (rotate x) * scalar V (mapped A (rotate x)) := by
  choose y hY using fun i => (wick_decode ht (x i)).2
  obtain ⟨hb,b,hB⟩ := wick_decode ht 0
  have hey : mapped A (rotate x) = rotate y := funext hY
  rw [hey] at hy ⊢
  have hreal (i) := (wick_decode ht (x i)).1
  have h₀' : 0 < (denom A (wick 0)).re := by simpa
  have h₁ : x ∈ Conf (Fin n) R3 := fun _ _ h => hx.injective (congrArg (fun u : R3 => u 0) h)
  have h₂ := distance_value hi hc hg h₁ hn hp h₀' b
    (y := y) (fun i => by
      simpa only [sub_zero] using wick_distance hA (hp i) h₀' (hreal i) hb (hY i) hB)
    (fun i j => wick_distance hA (hp i) (hp j) (hreal i) (hreal j) (hY i) (hY j))
  have hm : multiplier Δ A (rotate x) = ↑(∏ i, (denom A (wick (x i))).re^(-Δ)) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => factor_real (hreal i) (hp i) _
  rw [hm,rotate,rotate,scalar_wick hi hc hv he hd (euclidean hi hc) hx,
    scalar_wick hi hc hv he hd (euclidean hi hc) (ordered_tube.mp hy),← Complex.ofReal_mul,h₂]

end
end ConformalQFT.Spacetime.Projective
