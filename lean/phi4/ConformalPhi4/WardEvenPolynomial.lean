import ConformalPhi4.WardHomogeneous
import ConformalPhi4.WardLinearJet

/-! Triangular matching of the even small-set polynomial. The derivatives
are taken after subtracting the already determined lower powers. -/
open MeasureTheory Finset Filter
open scoped ENNReal Pointwise
namespace ConformalPhi4.BMS.Projection
noncomputable section
open Flow Flow.FC Tiling Classical
set_option maxHeartbeats 700000

variable {L σ : ℕ} {hσ : 2 ≤ σ} {X Z : Finset Blk} {h t κ d s : ℝ}
open Spatial
variable {z : E3} (x : X) (hz : z ∈ cube x.val.pos)
  {f V : Field σ hσ X → ℂ} (B : TraceBound σ hσ X)
local notation "oX" => Spatial.one σ hσ X
local notation "aX" => axis σ hσ X z
local notation "VX" => Field σ hσ X

def read (a : Low) (v : VX) : ℂ := atPoint x a z hz v

lemma read_smul (a : Low) (t : ℝ) (v : VX) :
    read x hz a (t • v) = (t:ℂ)*read x hz a v := by
  simp [read,map_smul]

include B in
lemma read_regular (a : Low) : Regular (read (hσ := hσ) x hz a) := by
  exact Regular.of_comp (evaluation x hz B a)
    (fun φ => trace_le_direction φ x a hz) (f := Complex.ofReal) Complex.ofRealCLM.contDiff

def secondCoef (f V : VX → ℂ) := diag 2 f oX * Complex.exp (V 0) / 2
def crossCoef (z : E3) (f V : VX → ℂ) (j : Fin 3) :=
  hess f oX (axis σ hσ X z j) * Complex.exp (V 0)
def fourthCoef (f V : VX → ℂ) := diag 4 f oX * Complex.exp (V 0) / 24

def quadratic (f V : VX → ℂ) (v : VX) :=
  secondCoef f V * (read x hz (zeroIndex 2) v)^2 +
    ∑ j, crossCoef z f V j * read x hz (zeroIndex 2) v * read x hz (first j) v

def quartic (f V : VX → ℂ) (v : VX) :=
  fourthCoef f V * (read x hz (zeroIndex 2) v)^4

def afterTwo (f V : VX → ℂ) :=
  peel (residual f V) (quadratic x hz (residual f V) V) V
def evenRest (f V : VX → ℂ) :=
  peel (afterTwo x hz f V) (quartic x hz (afterTwo x hz f V) V) V

def evenPoly (f V : VX → ℂ) (v : VX) :=
  matchZero f V + quadratic x hz (residual f V) V v + quartic x hz (afterTwo x hz f V) V v

theorem evenRest_eq (v : VX) :
    evenRest x hz f V v = f v - evenPoly x hz f V v * Complex.exp (-V v) := by
  simp only [evenRest,evenPoly,peel,afterTwo,residual]; ring

include B in
lemma quadratic_regular : Regular (quadratic x hz f V) := by
  have h := read_regular x hz B (zeroIndex 2)
  simp only [show quadratic x hz f V = fun v => secondCoef f V *
      (read x hz (zeroIndex 2) v * read x hz (zeroIndex 2) v) +
      ∑ j, crossCoef z f V j * read x hz (zeroIndex 2) v * read x hz (first j) v by
    funext; rw [quadratic,pow_two]]
  exact ((Regular.const _).mul (h.mul h)).add (Regular.sum _ fun j _ =>
    ((Regular.const _).mul h).mul (read_regular x hz B (first j)))

include B in
lemma quartic_regular : Regular (quartic x hz f V) := by
  have h := read_regular x hz B (zeroIndex 2)
  have hp : Regular (fun (v : VX) => read x hz (zeroIndex 2) v ^ 4) := by
    simp only [show 4 = 2*2 from rfl,pow_mul,pow_two]
    exact (h.mul h).mul (h.mul h)
  exact (Regular.const _).mul hp

include B in
theorem stages_regular (hf : Regular f) (hv : Regular V) :
    Regular (afterTwo x hz f V) ∧ Regular (evenRest x hz f V) := by
  have h : Regular (afterTwo x hz f V) :=
    (residual_regular hf hv).sub ((quadratic_regular x hz B).mul hv.neg.exp)
  exact ⟨h,h.sub ((quartic_regular x hz B).mul hv.neg.exp)⟩

lemma quadratic_hom : Homogeneous 2 (quadratic x hz f V) := by
  intro t v
  simp only [quadratic,read_smul,Complex.real_smul,Complex.ofReal_pow,Fin.sum_univ_three]
  ring

lemma quartic_hom : Homogeneous 4 (quartic x hz f V) := by
  intro t v
  simp only [quartic,read_smul,Complex.real_smul,Complex.ofReal_pow]
  ring

theorem evenRest_even (hf : ∀ v, f (-v) = f v) (hv : ∀ v, V (-v) = V v) :
    ∀ v, evenRest x hz f V (-v) = evenRest x hz f V v := by
  have h (v : VX) : residual f V (-v) = residual f V v := by simp only [residual,hf,hv]
  exact peel_even (peel_even h hv (quadratic_hom x hz) (by decide)) hv
    (quartic_hom x hz) (by decide)

lemma diagonal_two (f V : VX → ℂ) : quadratic x hz f V oX = secondCoef f V := by
  simp [quadratic,read,dual_one,grad_one]

lemma diagonal_axis (f V : VX → ℂ) (j : Fin 3) : quadratic x hz f V (aX j) = 0 := by
  simp [quadratic,read,dual_axis]

lemma diagonal_sum (f V : VX → ℂ) (j : Fin 3) :
    quadratic x hz f V (oX + aX j) = secondCoef f V + crossCoef z f V j := by
  simp [quadratic,read,map_add,dual_one,dual_axis,grad_one,grad_axis,apply_ite Complex.ofReal,mul_ite]

lemma diagonal_four (f V : VX → ℂ) : quartic x hz f V oX = fourthCoef f V := by
  simp [quartic,read,dual_one]

theorem evenRest_zero : evenRest x hz f V 0 = 0 := by
  have h : residual f V 0 = 0 := by
    rw [residual,matchZero,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one,sub_self]
  simp [evenRest,afterTwo,peel,h,quadratic,quartic,read]


lemma smooth_regular (hf : Regular f) : ContDiff ℝ 9 f := by
  obtain ⟨J,hJ⟩ := hf
  rw [← hJ]; exact J.smooth

include B in
theorem evenRest_flat (hf : Regular f) (hv : Regular V) : flat z (evenRest x hz f V) := by
  let R := residual f V
  let J := evenRest x hz f V
  have hr := smooth_regular (residual_regular hf hv)
  have ht := smooth_regular (stages_regular x hz B hf hv).1
  have hj := smooth_regular (stages_regular x hz B hf hv).2
  have hs := smooth_regular hv
  have d₂ (v : VX) : diag 2 J v =
      diag 2 R v - 2 * quadratic x hz R V v * Complex.exp (-V 0) := by
    unfold J evenRest
    rw [diag_peel ht (smooth_regular (quartic_regular x hz B)) hs (quartic_hom x hz)
      (by decide) (by decide)]
    unfold afterTwo
    rw [diag_peel hr (smooth_regular (quadratic_regular x hz B)) hs (quadratic_hom x hz)
      (by decide) (by decide)]
    norm_num [Nat.factorial,R]
  have h : Complex.exp (V 0) * Complex.exp (-V 0) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  refine ⟨evenRest_zero x hz,?_,?_,?_⟩
  · change hess J oX oX = 0
    rw [hess_diag,d₂,diagonal_two,secondCoef]
    linear_combination -diag 2 R oX * h
  · intro i
    have h₁ := polarization hj oX (aX i)
    change diag 2 J _ - diag 2 J _ - diag 2 J _ = 2 * hess J _ _ at h₁
    rw [d₂,d₂,d₂,diagonal_two,diagonal_axis,diagonal_sum,crossCoef] at h₁
    change hess J oX (aX i) = 0
    linear_combination (polarization hr oX (aX i) - h₁)/2 - hess R oX (aX i) * h
  · change diag 4 (peel _ _ _) oX = 0
    rw [diag_peel ht (smooth_regular (quartic_regular x hz B)) hs (quartic_hom x hz)
      (by decide) (by decide),diagonal_four,fourthCoef]
    norm_num [Nat.factorial]
    linear_combination -diag 4 (afterTwo x hz f V) oX * h

end
end ConformalPhi4.BMS.Projection
