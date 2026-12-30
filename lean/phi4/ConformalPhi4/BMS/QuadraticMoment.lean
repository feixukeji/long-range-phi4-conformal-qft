import ConformalPhi4.BMS.Interpolation
import ConformalPhi4.BMS.GaussianDerivatives
import ConformalPhi4.WardWickAverage
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! 二点 Wick 平均。先用矩母函数的微分方程求一元矩，再极化到两个点。
允许两个点重合、方差为零以及退化的二维高斯律。 -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false
namespace Moment

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {f g : Ω → ℝ} {a b : ℝ}

structure Mean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  int : Integrable f μ
  eq : (∫ x, f x ∂μ) = a

namespace Mean
lemma add (hf : Mean μ f a) (hg : Mean μ g b) :
    Mean μ (fun x => f x + g x) (a+b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int,hf.eq,hg.eq]⟩
lemma sub (hf : Mean μ f a) (hg : Mean μ g b) :
    Mean μ (fun x => f x - g x) (a-b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int,hf.eq,hg.eq]⟩
lemma mul (hf : Mean μ f a) (c : ℝ) : Mean μ (fun x => c * f x) (c*a) :=
  ⟨hf.int.const_mul _, by rw [integral_const_mul,hf.eq]⟩
lemma div (hf : Mean μ f a) (c : ℝ) : Mean μ (fun x => f x / c) (a/c) :=
  ⟨hf.int.div_const _, by rw [integral_div,hf.eq]⟩
lemma const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) : Mean μ (fun _ => c) c :=
  ⟨integrable_const _,by simp⟩
lemma congr (hf : Mean μ f a) (h : ∀ x, f x = g x) (he : a = b) : Mean μ g b :=
  (funext h : f = g) ▸ he ▸ hf
end Mean

def raw (a v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n+2 => a * raw a v (n+1) + (n+1:ℝ)*v*raw a v n

lemma mgf_rec (a v : ℝ) (n : ℕ) :
    let F := fun t : ℝ => Real.exp (t*a + v*t^2/2)
    iteratedDeriv n F 0 = raw a v n := by
  intro F
  have hd : deriv F = fun t => (a + v*t)*F t := by
    funext t
    refine (((hasDerivAt_id' t).mul_const a).add
      ((((hasDerivAt_id' t).pow 2).const_mul v).div_const 2)).exp.deriv.trans ?_
    simp only [F,Pi.add_apply,Pi.pow_apply]; push_cast; ring
  have hs (n : ℕ) : ContDiff ℝ n F := by unfold F; fun_prop
  have step (j : ℕ) : iteratedDeriv (j+2) F 0 =
      a * iteratedDeriv (j+1) F 0 + (j+1:ℝ)*v*iteratedDeriv j F 0 := by
    rw [iteratedDeriv_succ',hd]
    have he : (fun t => (a + v*t)*F t) = fun t => a*F t + v*(t*F t) := by funext; ring
    rw [he,iteratedDeriv_fun_add (f := fun t => a*F t) (g := fun t => v*(t*F t))
      (contDiff_const.mul (hs (j+1))).contDiffAt
      (contDiff_const.mul (contDiff_id.mul (hs (j+1)))).contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_mul (f := fun x : ℝ => x) contDiffAt_id (hs (j+1)).contDiffAt]
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · simp [iteratedDeriv_fun_id_zero]; ring
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero,hi]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [F,raw]
    | 1 => rw [iteratedDeriv_one,hd]; simp [F,raw]
    | n+2 => rw [step,ih (n+1) (by omega),ih n (by omega),raw]

lemma raw_mean [IsProbabilityMeasure μ] (hf : HasGaussianLaw f μ) (h₀ : ∫ x, f x ∂μ = 0)
    (hv : ∫ x, f x ^ 2 ∂μ = b) (a : ℝ) (n : ℕ) :
    Mean μ (fun x => (f x + a)^n) (raw a b n) := by
  have he := hf.map_eq_gaussianReal
  rw [h₀] at he
  have hv' : Var[f;μ] = b := by rw [variance_eq_sub hf.memLp_two,h₀]; simpa using hv
  have hh : mgf (fun x => f x + a) μ = fun t => Real.exp (t*a + b*t^2/2) := by
    funext t
    rw [mgf_add_const,mgf_gaussianReal he,zero_mul,zero_add,
      Real.coe_toNNReal _ (variance_nonneg _ _),hv',← Real.exp_add,add_comm]
  have hm : 0 ∈ interior (integrableExpSet (fun x => f x+a) μ) := by
    rw [show integrableExpSet (fun x => f x+a) μ = Set.univ by
      refine Set.eq_univ_of_forall fun t => mgf_pos_iff.mp ?_
      rw [hh]; positivity]
    simp
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet hm n,?_⟩
  have h := (iteratedDeriv_mgf_zero hm n).symm
  rw [hh,mgf_rec] at h
  exact h

def w6 (c x : ℝ) := x^6 - 15*c*x^4 + (45*c^2)*x^2 - 15*c^3
def w8 (c x : ℝ) := x^8 - 28*c*x^6 + (210*c^2)*x^4 - (420*c^3)*x^2 + 105*c^4

structure Moments (μ : Measure Ω) (f : Ω → ℝ) (a c d : ℝ) : Prop where
  two : Mean μ (fun x => wick2 c (f x)) (wick2 d a)
  four : Mean μ (fun x => wick4 c (f x)) (wick4 d a)
  six : Mean μ (fun x => w6 c (f x)) (w6 d a)
  eight : Mean μ (fun x => w8 c (f x)) (w8 d a)

lemma moments [IsProbabilityMeasure μ] (hf : HasGaussianLaw f μ) (h₀ : ∫ x, f x ∂μ = 0)
    (hv : ∫ x, f x ^ 2 ∂μ = b) (a c : ℝ) :
    Moments μ (fun x => f x + a) a c (c-b) := by
  have h := raw_mean hf h₀ hv a
  refine ⟨?_,?_,?_,?_⟩
  · exact ((h 2).sub (Mean.const μ c)).congr (fun _ => rfl) (by simp only [raw,wick2]; ring)
  · exact (((h 4).sub ((h 2).mul (6*c))).add (Mean.const μ (3*c^2))).congr
      (fun _ => rfl) (by simp only [raw,wick4]; push_cast; ring)
  · exact ((((h 6).sub ((h 4).mul (15*c))).add ((h 2).mul (45*c^2))).sub
      (Mean.const μ (15*c^3))).congr (fun _ => rfl) (by simp only [raw,w6]; push_cast; ring)
  · exact (((((h 8).sub ((h 6).mul (28*c))).add ((h 4).mul (210*c^2))).sub
      ((h 2).mul (420*c^3))).add (Mean.const μ (105*c^4))).congr (fun _ => rfl)
      (by simp only [raw,w8]; push_cast; ring)

/-! 按两点的相同次数极化。六次取奇部，八次取偶部，交换两个系数
后相加以消去其它混合次数。 -/
def var (c r s t : ℝ) := (s^2+t^2)*c + 2*s*t*r
def mix (u v s t : ℝ) := s*u + t*v
def two (u v c r : ℝ) := (wick2 c u + wick2 c v - W11 u v c r)/2
def four (u v c r : ℝ) := (wick4 c u + wick4 c v - W22 u v c r)/2
def eight (u v c r : ℝ) :=
  wick4 c u * wick4 c v - 16*r*W33 u v c r - 72*r^2*four u v c r -
    96*r^3*two u v c r - 24*r^4

lemma pol₂ (u v c r : ℝ) :
    (wick2 (var c r 1 1) (mix u v 1 1) - wick2 (var c r 1 (-1)) (mix u v 1 (-1)))/4 =
      two u v c r := by unfold two W11 var mix wick2; ring

lemma pol₄ (u v c r : ℝ) :
    (wick4 (var c r 1 1) (mix u v 1 1) + wick4 (var c r 1 (-1)) (mix u v 1 (-1))
      - 2 * (wick4 c u + wick4 c v))/12 = four u v c r := by
  unfold four W22 var mix wick4; ring

lemma pol₆ (u v c r : ℝ) :
    let P := fun s t => w6 (var c r s t) (mix u v s t)
    (34*(P 1 1 - P 1 (-1)) - ((P 1 2 - P 1 (-2)) + (P 2 1 - P 2 (-1))))/720 =
      W33 u v c r := by
  intro P
  unfold P w6 var mix W33; ring

lemma pol₈ (u v c r : ℝ) :
    let P := fun s t => w8 (var c r s t) (mix u v s t)
    (68*(P 1 1 + P 1 (-1)) - (P 1 2 + P 1 (-2) + (P 2 1 + P 2 (-1))) +
      378*(w8 c u + w8 c v))/5040 = eight u v c r := by
  intro P
  unfold P w8 var mix eight four two W33 W22 W11 wick4 wick2; ring

structure PairLaw (μ : Measure Ω) (f g : Ω → ℝ) (u v c r d s : ℝ) : Prop where
  left : Moments μ f u c d
  right : Moments μ g v c d
  both : ∀ a b, Moments μ (fun x => mix (f x) (g x) a b) (mix u v a b)
    (var c r a b) (var d s a b)

variable {u v c r d s : ℝ}

namespace PairLaw
variable (H : PairLaw μ f g u v c r d s)
include H

lemma mean₂ : Mean μ (fun x => two (f x) (g x) c r) (two u v d s) :=
  ((((H.both 1 1).two).sub (H.both 1 (-1)).two).div 4).congr
    (fun _ => pol₂ ..) (pol₂ ..)

lemma mean₄ : Mean μ (fun x => four (f x) (g x) c r) (four u v d s) :=
  (((((H.both 1 1).four).add (H.both 1 (-1)).four).sub
    ((H.left.four.add H.right.four).mul 2)).div 12).congr (fun _ => pol₄ ..) (pol₄ ..)

lemma mean₆ : Mean μ (fun x => W33 (f x) (g x) c r) (W33 u v d s) := by
  have h (a b : ℝ) := ((H.both a b).six).sub (H.both a (-b)).six
  exact ((((h 1 1).mul 34).sub ((h 1 2).add (h 2 1))).div 720).congr
    (fun _ => pol₆ ..) (pol₆ ..)

lemma mean₈ : Mean μ (fun x => eight (f x) (g x) c r) (eight u v d s) := by
  have h (a b : ℝ) := ((H.both a b).eight).add (H.both a (-b)).eight
  exact (((((h 1 1).mul 68).sub ((h 1 2).add (h 2 1))).add
    ((H.left.eight.add H.right.eight).mul 378)).div 5040).congr (fun _ => pol₈ ..) (pol₈ ..)

lemma mean11 : Mean μ (fun x => W11 (f x) (g x) c r) (W11 u v d s) := by
  exact ((H.left.two.add H.right.two).sub (H.mean₂.mul 2)).congr
    (fun _ => by unfold two; ring) (by unfold two; ring)

lemma mean22 : Mean μ (fun x => W22 (f x) (g x) c r) (W22 u v d s) := by
  exact ((H.left.four.add H.right.four).sub (H.mean₄.mul 2)).congr
    (fun _ => by unfold four; ring) (by unfold four; ring)

end PairLaw

def created (u v c r s : ℝ) :=
  8*(r-s)*W33 u v c s - 18*(r^2-s^2)*W22 u v c s - 24*(r^3-s^3)*W11 u v c s

def localPart (u c r s : ℝ) :=
  36*(r^2-s^2)*wick4 c u + 48*(r^3-s^3)*wick2 c u + 12*(r^4-s^4)

lemma PairLaw.centered [IsProbabilityMeasure μ] (H : PairLaw μ f g u v c r d s) :
    Mean μ (fun x => (wick4 c (f x) - wick4 d u) * (wick4 c (g x) - wick4 d v) / 2)
      (created u v d r s + (localPart u d r s + localPart v d r s)/2) := by
  have h := (((H.mean₈.add (H.mean₆.mul (16*r))).add
    (H.mean₄.mul (72*r^2))).add (H.mean₂.mul (96*r^3))).add (Mean.const μ (24*r^4))
  refine ((((h.sub (H.left.four.mul (wick4 d v))).sub (H.right.four.mul (wick4 d u))).add
    (Mean.const μ (wick4 d u*wick4 d v))).div 2).congr ?_ ?_
  · intro x; unfold eight; ring
  · unfold created localPart eight four two; ring

variable {σ L : ℕ} {K₁ ε : ℝ} {D : CovarianceData K₁ σ L ε}

lemma gamma_symm (M : FluctuationLaw D) (x y : E3) :
    (D.Γ : E3 → ℝ) (y-x) = (D.Γ : E3 → ℝ) (x-y) := by
  rw [← M.covariance,← M.covariance]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)

def remain (D : CovarianceData K₁ σ L ε) (y : E3) :=
  (D.C : E3 → ℝ) y - (D.Γ : E3 → ℝ) y

theorem pair_law (M : FluctuationLaw D) (x y : E3) (u v : ℝ) :
    PairLaw M.P (fun ζ => (ζ : E3 → ℝ) x + u) (fun ζ => (ζ : E3 → ℝ) y + v) u v
      (D.cov.C 0) (D.cov.C (x-y)) (ctAt L ε D.cov) (remain D (x-y)) := by
  have := M.probability
  have h (z : E3) (a : ℝ) := moments (M.gaussian.hasGaussianLaw_eval z) (M.centered z)
    (show (∫ ζ, ((ζ:E3 → ℝ) z)^2 ∂M.P) = (D.Γ:E3 → ℝ) 0 by
      simpa only [pow_two,sub_self] using M.covariance z z) a ((D.C:E3 → ℝ) 0)
  simp only [Wick.split] at h
  refine ⟨h x u,h y v,fun a b => ?_⟩
  obtain ⟨hgauss,hmean,hvar⟩ := GaussianSquare.stationary_id M (Fin 2) ![x,y] ![a,b]
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,id_eq,
    sub_self,gamma_symm M x y] at hgauss hmean hvar
  have H := moments hgauss hmean hvar (mix u v a b)
    (var (D.cov.C 0) (D.cov.C (x-y)) a b)
  convert H using 1
  · funext ζ; unfold mix; ring
  · rw [← Wick.split]; simp only [remain,var]; ring

end Moment
end
end ConformalPhi4.BMS.Order.Interpolation
