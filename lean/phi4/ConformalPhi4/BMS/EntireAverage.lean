import ConformalPhi4.BMS.Interpolation
import ConformalPhi4.BMS.Regularity
import ConformalPhi4.WardEntire
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! 涨落乘积是关于辅助参数的有限次多项式。选择一个小圆盘内的有限
插值节点，从节点处的可积性和实场正则性推出平均的全部喷射整性。 -/
open MeasureTheory Filter Topology Finset
namespace ConformalPhi4.BMS.Order.Interpolation
open Flow Flow.FC Tiling Classical Joint Reblock
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

namespace Grid
open Polynomial
variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Degree (k : ℕ) (f : ℂ → ℂ) := ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ ∀ z, f z = p.eval z

lemma cubic (a b c : ℂ) : Degree 3 (fun z => z*a + z^2*b + z^3*c) := by
  refine ⟨X*C a + X^2*C b + X^3*C c,?_,fun z => by simp; ring⟩
  refine (natDegree_add_le ..).trans (max_le ?_ ?_)
  · refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    all_goals exact (natDegree_mul_le ..).trans (by simp)
  · exact (natDegree_mul_le ..).trans (by simp)

lemma prod {ι : Type} (S : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ S, Degree k (f i)) :
    Degree (S.card*k) (fun z => ∏ i ∈ S, f i z) := by
  unfold Degree at hf
  choose! P hP he using hf
  refine ⟨∏ i ∈ S, P i,?_,fun z => ?_⟩
  · refine (natDegree_prod_le ..).trans ?_
    exact (sum_le_sum hP).trans_eq (by rw [sum_const,smul_eq_mul])
  · rw [eval_prod]
    exact prod_congr rfl fun i hi => he i hi z

theorem integral {μ : Measure Sm} {F : ℂ → Sm → E → ℂ} {r : ℝ} (hr : 0 < r)
    (hP : ∀ ζ φ, Degree k (fun z => F z ζ φ))
    (h : ∀ z : ℂ, ‖z‖ < r →
      (∀ φ, Integrable (fun ζ => F z ζ φ) μ) ∧ ContDiff ℝ n (fun φ => ∫ ζ, F z ζ φ ∂μ)) :
    EntireJet n (fun z φ => ∫ ζ, F z ζ φ ∂μ) := by
  let S := range (k+1)
  let v : ℕ → ℂ := fun j => ((r/((j:ℝ)+2):ℝ) : ℂ)
  have hv (j) : ‖v j‖ < r := by
    rw [show v j = ((r/((j:ℝ)+2):ℝ):ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr.le (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hinj : Set.InjOn v S := by
    intro i _ j _ he
    unfold v at he
    rw [Complex.ofReal_inj,div_eq_div_iff (by positivity) (by positivity)] at he
    have hj : (j:ℝ) + 2 = i + 2 := mul_left_cancel₀ hr.ne' he
    exact_mod_cast (by linarith : (i:ℝ) = j)
  let b i z := (Lagrange.basis S v i).eval z
  have heq (z : ℂ) (ζ : Sm) (φ : E) :
      F z ζ φ = ∑ i ∈ S, b i z * F (v i) ζ φ := by
    obtain ⟨p,hp,he⟩ := hP ζ φ
    have hdeg : p.degree < S.card :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simp [S]; omega))
    have ht := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hinj hdeg)
    change ∀ z, F z ζ φ = p.eval z at he
    rw [he z]
    refine ht.trans ?_
    rw [Lagrange.interpolate_apply,eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    simp only [b,eval_mul,eval_C,he,mul_comm]
  have he (z : ℂ) (φ : E) :
      (∫ ζ, F z ζ φ ∂μ) = ∑ i ∈ S, b i z * ∫ ζ, F (v i) ζ φ ∂μ := by
    rw [show (fun ζ => F z ζ φ) = fun ζ => ∑ i ∈ S, b i z * F (v i) ζ φ from
      funext fun ζ => heq z ζ φ]
    rw [integral_finsetSum _ fun i _ => ((h (v i) (hv i)).1 φ).const_mul (b i z)]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  rw [show (fun z φ => ∫ ζ, F z ζ φ ∂μ) =
    fun z φ => ∑ i ∈ S, b i z * ∫ ζ, F (v i) ζ φ ∂μ from funext fun z => funext (he z)]
  exact EntireJet.sum S fun i _ => (EntireJet.scalar (Lagrange.basis S v i).differentiable).mul
    (EntireJet.fixed (h _ (hv i)).2)

end Grid

variable {n σ L : ℕ} {hσ : 2 ≤ σ} {S : Finset Label}

def factors (L : ℕ) (ε : ℝ) (D : Cov) (u : StepInput σ hσ)
    (z : ℂ) : ∀ i : Label, Kernel σ hσ (site i)
  | .inl X => activity L ε D u z X
  | .inr _ => single u.g u.m (D.C 0) (ctAt L ε D) z

def liftedSample (L : ℕ) (ε : ℝ) (D : Cov) (u : StepInput σ hσ) (S : Finset Label)
    (z : ℂ) (ζ : Sm) := pieces (factors L ε D u z) S (restrictSmooth σ hσ (occ S) ζ)

lemma sample_degree (L : ℕ) (ε : ℝ) (D : Cov) (u : StepInput σ hσ) (S : Finset Label)
    (ζ : Sm) (φ : Field σ hσ (occ S)) :
    Grid.Degree (S.card*3) (fun z => liftedSample L ε D u S z ζ φ) := by
  refine Grid.prod S (fun i z => piece (factors L ε D u z) i
    (restrictSmooth σ hσ (occ S) ζ) φ) fun i hi => ?_
  simp only [piece,dif_pos (subset_site hi)]
  cases i with
  | inl X =>
    simp only [factors,activity]
    simpa only [mul_zero,zero_add] using Grid.cubic 0 _ _
  | inr x => exact Grid.cubic ..

theorem sample_entire {ε h κ α r : ℝ} {μ : Measure Sm} {D : Cov} {u : StepInput σ hσ}
    (ho : Odd L) (hs : 4 ≤ σ) (hr : 0 < r) (hh : 0 < h) (hk : 0 < κ)
    (had : ∀ z : ℂ, ‖z‖ < r →
      ∃ K : ∀ X, DoubleActivity n σ hσ X, ∃ P : ∀ l : Blk, DoubleActivity n σ hσ {l},
        Fluct.data K P = factors L ε D u z ∧ Fluct.Admissible L h κ α K P)
    (hc : Ok (Tch L) S) (hy : ∀ x ∈ occ S, x.lev = 0)
    (hi : Integrable (fun ζ => fluctReg (3*κ) α (restrictSmooth σ hσ (occ S) ζ)) μ) :
    EntireJet n (fun z φ => ∫ ζ, liftedSample L ε D u S z ζ φ ∂μ) := by
  refine Grid.integral hr (sample_degree L ε D u S) ?_
  intro z hz
  obtain ⟨K,P,he,h⟩ := had z hz
  have he' : liftedSample L ε D u S z = Fluct.sample K P S := by
    unfold liftedSample Fluct.sample
    rw [he]
  have hw := Fluct.weak_sample ho hc hs hh hk h hy hi
  rw [he']
  refine ⟨fun φ => ?_, hw.contDiff⟩
  simpa only [iteratedFDeriv_zero_apply] using hw.int_eval (Nat.zero_le n) φ Fin.elim0

end
end ConformalPhi4.BMS.Order.Interpolation
