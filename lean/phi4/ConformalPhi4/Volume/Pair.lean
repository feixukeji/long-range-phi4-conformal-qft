import ConformalPhi4.Volume.Step
import ConformalPhi4.WardSourceApprox

open MeasureTheory Finset
namespace ConformalPhi4.Volume
noncomputable section
open Flow Flow.FC Cluster Polymer Extraction Ins Classical

variable {a L : ℕ} [NeZero a] [NeZero L] {R : Type} [CommRing R]

theorem marked_mul (v : Site a → R) (K k : Pol a R) (r : R) :
    Marked v K (fun X => r * k X) = r * Marked v K k := by
  simp only [Marked,insertOne,mul_sum,mul_assoc]

theorem pair_mul (v : Site a → R) (K k l : Pol a R) (r : R) :
    Pair v K (fun X => r * k X) l = r * Pair v K k l := by
  unfold Pair insertTwo
  rw [mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [mul_left_comm r,mul_sum _ _ r]
  exact congrArg (l Y * ·) (sum_congr rfl fun X _ => mul_assoc _ _ _)

theorem pair_eq (v : Site a → R) (K : Pol a R) {k l : Pol a R} {x y : Site a}
    (hk : At x k) (hl : At y l) :
    Pair v K k l = Z v (K+k+l) - Z v (K+k) - Z v (K+l) + Z v K := by
  have hw (i : Site a) : At i (0 : Pol a R) := fun _ _ => rfl
  have h := gas_cross adj_refl (fun _ _ => adj_symm) univ v K hk hl (hw x) (hw y)
  simp only [add_zero,insertOne,Pi.zero_apply,zero_mul,sum_const_zero] at h
  exact h.symm

namespace Slice
variable {s : Slice a L} {γ : Measure Sm} {K k l : Pol (a*L) (Sm → ℂ)}
  {x y : Site (a*L)}
local notation "π" => parent a L

theorem output_pair (s : Slice a L) (γ : Measure Sm) (K : Pol (a*L) (Sm → ℂ))
    (hk : At x k) (hl : At y l) :
    Z s.coarse (s.output γ (K+k+l)) - Z s.coarse (s.output γ (K+k)) -
      Z s.coarse (s.output γ (K+l)) + Z s.coarse (s.output γ K) =
    Pair s.coarse (s.output γ K) (s.linear γ K k) (s.linear γ K l) +
      Marked s.coarse (s.output γ K) (s.joint γ K k l) := by
  obtain ⟨hx,hy⟩ := s.joint_at γ K hk hl
  have h := gas_cross adj_refl (fun _ _ => adj_symm) univ s.coarse (s.output γ K)
    (s.linear_at γ K hk) (s.linear_at γ K hl) hx hy
  have he : s.output γ K + s.linear γ K k + s.linear γ K l + s.joint γ K k l =
      s.output γ (K+k+l) := by unfold linear joint; abel
  rw [he,linear,linear,add_sub_cancel,add_sub_cancel] at h
  exact h

variable {D : DCutoff} {Δ : ℝ} (ha : 3 ≤ a) (hL : 1 < L)
  (law : ShellLaw D Δ a L γ) (hp : ∀ i : Site (a*L), s.p i ∈ localRing L {parent a L i})
include ha hL law hp

theorem step_pair (h : s.Admissible γ K) (hk : At x k) (hl : At y l)
    (h₁ : s.Admissible γ (K+k)) (h₂ : s.Admissible γ (K+l))
    (h₃ : s.Admissible γ (K+k+l)) :
    (∫ φ, Pair s.fine K k l φ ∂γ) = s.total *
      (Pair s.coarse (s.output γ K) (s.linear γ K k) (s.linear γ K l) +
        Marked s.coarse (s.output γ K) (s.joint γ K k l)) := by
  have i₁ := h₁.integral ha hL law
  have i₂ := h₂.integral ha hL law
  have i₃ := h₃.integral ha hL law
  rw [pair_eq _ _ hk hl,← s.output_pair γ K hk hl]
  simp only [Pi.add_apply,Pi.sub_apply]
  erw [integral_add (((i₃.sub i₁).sub i₂)) (h.integral ha hL law),
    integral_sub (i₃.sub i₁) i₂,integral_sub i₃ i₁,step ha hL law hp h₃,
    step ha hL law hp h₁,step ha hL law hp h₂,step ha hL law hp h]
  ring

/-- Factoring the Gaussian variance out of the marked expectation. The weight r
can be formed using the periodic variance. It is put on k, never on K. -/
theorem step_source (h : s.Admissible γ K) (hk : At x k) (j : E3 → ℝ)
    (h' : s.Admissible γ (K + fun X φ => Complex.exp
      (BMS.FluctuationLaw.smearSource j φ - (ProbabilityTheory.variance
        (BMS.FluctuationLaw.smearSource j) γ : ℂ)/2) * k X φ)) :
    let b : ℂ := (ProbabilityTheory.variance (BMS.FluctuationLaw.smearSource j) γ : ℂ)/2
    let w := fun X φ => Complex.exp ((BMS.FluctuationLaw.smearSource j φ : ℂ)-b) * k X φ
    (∫ φ, Complex.exp (BMS.FluctuationLaw.smearSource j φ : ℂ) * Marked s.fine K k φ ∂γ) =
      Complex.exp b * (s.total * Marked s.coarse (s.output γ K) (s.linear γ K w)) := by
  intro b w
  have hw : At x w := by
    intro X hx; funext φ; simp [w,hk X hx]
  rw [← step_marked ha hL law hp h h' hw,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  let r := fun ψ => Complex.exp ((BMS.FluctuationLaw.smearSource j ψ : ℂ)-b)
  change _ = Complex.exp b * Marked s.fine K (fun X => r * k X) φ
  rw [marked_mul,Pi.mul_apply,← mul_assoc]
  unfold r
  rw [← Complex.exp_add,add_sub_cancel]

end Slice
end
end ConformalPhi4.Volume
